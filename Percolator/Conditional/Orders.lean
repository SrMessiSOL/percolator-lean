import Percolator.Conditional.Book

/-!
# Collateralized orders and receipt posting

Position deposits cover the larger principal requirement in each asset
and the sum of quote fee holds. Positions are scoped to a decision.
The submission handler records a FIFO offset inside one price level.
Posting against the sealed book needs no signature or caller-supplied
fill. A void session bypasses posting and releases deposits directly.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

namespace Percolator.Conditional
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPubkeyQuery (readKey)

namespace Orders

abbrev bad := Err.invalidAccountData

/-- The exact remainder is below one million, so comparing the low
    words of the products suffices even when both products wrap. -/
@[noinline] def extra (quote rate floor : UInt64) : UInt64 :=
  if quote * rate == floor * 1000000 then 0 else 1

@[inline] def charge (quote rate : UInt64) : Scalar UInt64 := do
  let floor ← Scalar.mulDiv quote rate 1000000
  Scalar.add floor (extra quote rate floor)

accounts Place := book, position, ticket, decision, terms, user

structure Locks where
  cash : UInt64
  stock : UInt64
  yesCash : UInt64
  noCash : UInt64
  yesCoin : UInt64
  noCoin : UInt64
  fees : UInt64
  pending : UInt64
  yesBatch : UInt64
  noBatch : UInt64
  yesSide : UInt64
  noSide : UInt64

structure Submission where
  bookKey : Pubkey
  positionKey : Pubkey
  depth : Depth
  locks : Locks
  totalBid : UInt64
  totalAsk : UInt64
  world : UInt64
  batch : UInt64
  first : UInt64
  endSlot : UInt64
  low : UInt64
  step : UInt64
  lot : UInt64
  rate : UInt64
  buy : UInt64
  tick : UInt64
  lots : UInt64

structure Reservation where
  totalBid : UInt64
  totalAsk : UInt64
  prior : UInt64
  quote : UInt64
  coins : UInt64
  fees : UInt64
  pending : UInt64

open Place in
@[inline] def submission : Query (Fin count) 25 Submission := do
  check ((← ixLen) == 25) Err.invalidInstructionData
  check (← same (Position.q.decision position) (.account decision)) bad
  check (← same (Position.q.user position) (.account user)) bad
  check (← same (Book.q.decision book) (.account decision)) bad
  check (← same (Session.q.terms decision) (.account terms)) bad
  check ((← Session.q.outcome decision) == 0) bad
  check ((← Book.q.closed book) == 0) bad
  let locks : Locks := ⟨← Position.q.cash position, ← Position.q.stock position,
    ← Position.q.yesCash position, ← Position.q.noCash position,
    ← Position.q.yesCoin position, ← Position.q.noCoin position,
    ← Position.q.fees position, ← Position.q.pending position,
    ← Position.q.yesBatch position, ← Position.q.noBatch position,
    ← Position.q.yesSide position, ← Position.q.noSide position⟩
  return ⟨← readKey book, ← readKey position, ← readDepth book, locks,
    ← Book.q.totalBid book, ← Book.q.totalAsk book, ← Book.q.world book,
    ← Book.q.batch book, ← Book.q.first book, ← Book.q.endSlot book,
    ← Terms.q.low terms, ← Terms.q.step terms, ← Terms.q.lot terms,
    ← Terms.q.feeRate terms, ← arg 1, ← arg 9, ← arg 17⟩

@[noinline] def sameSide (lastBatch lastSide batch buy : UInt64) : Bool :=
  lastBatch < batch || (lastBatch == batch && lastSide == buy)

@[inline] def reserve (v : Submission) (slot : UInt64) : Scalar Reservation := do
  Scalar.require (v.first <= slot && slot < v.endSlot) bad
  Scalar.require (v.buy <= 1 && v.tick < 8 && v.lots > 0) Err.invalidArgument
  Scalar.require (v.world <= 1 && v.batch > 0) bad
  let yes := v.world == 0
  let buy := v.buy == 1
  let l := v.locks
  let last := Depth.pick yes l.yesBatch l.noBatch
  let side := Depth.pick yes l.yesSide l.noSide
  Scalar.require (sameSide last side v.batch v.buy) bad
  -- Checked totals bound the individual bucket updates and all depth sums.
  let bids ← Scalar.add v.totalBid (Depth.pick buy v.lots 0)
  let asks ← Scalar.add v.totalAsk (Depth.pick buy 0 v.lots)
  -- The seller may clear at the highest tick. The buyer pays at most its limit.
  let ix := Depth.pick buy v.tick 7
  let distance ← Scalar.mulDiv v.step ix 1
  let price ← Scalar.add v.low distance
  let amount ← Scalar.mulDiv v.lots price 1
  let hold ← charge amount v.rate
  let fees ← Scalar.add l.fees hold
  let quote ← Scalar.add (Depth.pick yes l.yesCash l.noCash) (Depth.pick buy amount 0)
  let size ← Scalar.mulDiv (Depth.pick buy 0 v.lots) v.lot 1
  let coins ← Scalar.add (Depth.pick yes l.yesCoin l.noCoin) size
  let available ← Scalar.sub l.cash fees
  Scalar.require (quote <= available && Depth.pick yes l.noCash l.yesCash <= available) bad
  Scalar.require (coins <= l.stock && Depth.pick yes l.noCoin l.yesCoin <= l.stock) bad
  let pending ← Scalar.add l.pending 1
  return ⟨bids, asks, bucket v.depth buy v.tick, quote, coins, fees, pending⟩

@[inline] def positionWrites (v : Submission) (b : Reservation) : Writes :=
  let yes := v.world == 0
  let l := v.locks
  Position.set [
    .yesCash (Depth.pick yes b.quote l.yesCash), .noCash (Depth.pick yes l.noCash b.quote),
    .yesCoin (Depth.pick yes b.coins l.yesCoin), .noCoin (Depth.pick yes l.noCoin b.coins),
    .fees b.fees, .pending b.pending,
    .yesBatch (Depth.pick yes v.batch l.yesBatch), .noBatch (Depth.pick yes l.noBatch v.batch),
    .yesSide (Depth.pick yes v.buy l.yesSide), .noSide (Depth.pick yes l.noSide v.buy)]

open Place in
@[inline] def placeHandler (_ : UInt64) : Handler 3 (Fin count) 25 Submission Reservation where
  targets := vec3 book position ticket
  specs := [(book, Book.account { writable := true }), (position, Position.account { writable := true }),
    (ticket, unused Ticket.size), (decision, Session.account {}), (terms, Terms.account {}),
    (user, {signer := true})]
  distinct := [(book, position), (book, ticket), (position, ticket)]
  errAlias := Err.invalidArgument
  read := submission
  compute := reserve
  fields := fun i v _ b => vec3
    (Book.set [.totalBid b.totalBid, .totalAsk b.totalAsk]
      (addWrites v.depth (v.buy == 1) v.tick v.lots))
    (positionWrites v b)
    (Ticket.init { book := v.bookKey, position := v.positionKey, buy := v.buy, tick := v.tick,
                   lots := v.lots, prior := b.prior, done := 0 }) i
  event := fun v _ b => ⟨16, v.world, v.tick, v.lots, b.prior⟩

accounts Post := book, position, ticket, decision, terms, config

structure Sealed where
  depth : Depth
  world : UInt64
  outcome : UInt64
  price : UInt64
  level : UInt64
  volume : UInt64
  burn : UInt64
  lot : UInt64
  rate : UInt64
  buy : UInt64
  tick : UInt64
  lots : UInt64
  prior : UInt64
  cash : UInt64
  stock : UInt64
  pending : UInt64
  rollover : UInt64

structure Posted where
  cash : UInt64
  stock : UInt64
  pending : UInt64
  rollover : UInt64
  fill : UInt64
  fee : UInt64

open Post in
@[inline] def sealedRead : Query (Fin count) 1 Sealed := do
  check ((← ixLen) == 1) Err.invalidInstructionData
  check (← same (Ticket.q.position ticket) (.account position)) bad
  check (← same (Ticket.q.book ticket) (.account book)) bad
  check (← same (Position.q.decision position) (.account decision)) bad
  check (← same (Book.q.decision book) (.account decision)) bad
  check (← same (Session.q.terms decision) (.account terms)) bad
  check (← same (Session.q.reward decision) (.account config)) bad
  check (← same (Terms.q.reward terms) (.account config)) bad
  check ((← Ticket.q.done ticket) == 0) bad
  check ((← Book.q.closed book) == 1) bad
  let outcome ← Session.q.outcome decision
  check (outcome == 1 || outcome == 2) bad
  return ⟨← readDepth book, ← Book.q.world book, outcome, ← Book.q.price book,
    ← Book.q.tick book, ← Book.q.volume book, ← Book.q.burn book,
    ← Terms.q.lot terms, ← Terms.q.feeRate terms,
    ← Ticket.q.buy ticket, ← Ticket.q.tick ticket, ← Ticket.q.lots ticket, ← Ticket.q.prior ticket,
    ← Position.q.cash position, ← Position.q.stock position, ← Position.q.pending position,
    ← Percolator.Reward.Rec.Reward.q.rollover config⟩

@[noinline] def eligible (buy : Bool) (index level : UInt64) : Bool :=
  if buy then level <= index else index <= level

@[noinline] def remaining (cap prior : UInt64) : UInt64 :=
  if prior < cap then cap - prior else 0

@[inline] def settle (v : Sealed) (_slot : UInt64) : Scalar Posted := do
  let buy := v.buy == 1
  let accepts := eligible buy v.tick v.level
  let chargeable := Depth.pick accepts v.lots 0
  let notional ← Scalar.mulDiv chargeable v.price 1
  let fee ← charge notional v.rate
  let rollover ← Scalar.add v.rollover fee
  let pending ← Scalar.sub v.pending 1
  -- Unfilled eligible and losing orders still pay. Only winners trade.
  let executable := Depth.pick (v.outcome == v.world + 1) chargeable 0
  let before ← Scalar.add (ahead v.depth buy v.tick) v.prior
  let cap ← Scalar.add v.volume (Depth.pick buy 0 v.burn)
  let fill ← Scalar.min executable (remaining cap before)
  let payment ← Scalar.mulDiv fill v.price 1
  let quantity ← Scalar.mulDiv fill v.lot 1
  let net ← Scalar.sub v.cash fee
  let debited ← Scalar.sub net (Depth.pick buy payment 0)
  let cash ← Scalar.add debited (Depth.pick buy 0 payment)
  let sold ← Scalar.sub v.stock (Depth.pick buy 0 quantity)
  let stock ← Scalar.add sold (Depth.pick buy quantity 0)
  return ⟨cash, stock, pending, rollover, fill, fee⟩

open Post in
@[inline] def postHandler (_ : UInt64) : Handler 3 (Fin count) 1 Sealed Posted where
  targets := vec3 position ticket config
  specs := [(book, Book.account {}), (position, Position.account { writable := true }),
    (ticket, Ticket.account { writable := true }), (decision, Session.account {}),
    (terms, Terms.account {}), (config, Percolator.Reward.Rec.Reward.account { writable := true })]
  distinct := [(position, ticket), (position, config), (ticket, config)]
  errAlias := Err.invalidArgument
  read := sealedRead
  compute := settle
  fields := fun i _ _ t => vec3
    (Position.set [.cash t.cash, .stock t.stock, .pending t.pending])
    (Ticket.set [.done 1])
    (Percolator.Reward.Rec.Reward.set [.rollover t.rollover]) i
  event := fun v _ b => ⟨20, v.world, b.fill, b.fee, b.pending⟩

end Orders

def placeOrder (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Orders.Place.count
    (fun i => Handler.entry Orders.placeHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def postOrder (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Orders.Post.count
    (fun i => Handler.entry Orders.postHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

end Percolator.Conditional
