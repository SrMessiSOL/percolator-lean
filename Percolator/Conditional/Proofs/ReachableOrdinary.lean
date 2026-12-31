import Percolator.Conditional.Proofs.ReachableWrites
import Percolator.Conditional.Proofs.BooksTerms
import Percolator.Conditional.Proofs.Books
import Percolator.Conditional.Proofs.Place
import Percolator.Conditional.Proofs.Post
import Percolator.Conditional.Proofs.Release
import Percolator.Conditional.Proofs.Preparation
import Percolator.Conditional.Proofs.Cleanup
import Percolator.Conditional.Proofs.CustodyCreate

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
namespace Percolator.Conditional.Proofs.ReachableOrdinary
open LeanSVM LeanSVM.Verify Percolator.Incentives
open Percolator.Conditional.Audit.Numbering
open Percolator.Conditional.Proofs.ReachableFrame
open Percolator.Conditional.Proofs.ReachableKey

open Percolator.Reward.Rec (Reward)
open Percolator.GovernanceModule (GovRealm)
open ReachableStatus (allWrites smallWrite)

variable {gov k : Pubkey} {c m : Chain} {n : Nat} {op : UInt8}

private theorem paying (links : Linked gov c) {a : Nat}
    (count : (m.acctOrEmpty k).lamports.toNat + a = (c.acctOrEmpty k).lamports.toNat)
    (eq : m.acctOrEmpty k = { c.acctOrEmpty k with lamports := (m.acctOrEmpty k).lamports })
    (empty : 0 < a → (c.acctOrEmpty k).data.size = 0) : Frame gov c m k := by
  by_cases due : 0 < a
  · exact sized (empty due) ((congrArg (fun x : ChainAcct => x.data.size) eq).trans (empty due))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  refine stable links ((congrArg ChainAcct.data eq).trans rfl) ((congrArg ChainAcct.owner eq).trans rfl) ?_
  intro was now
  have amount : a = 0 := by omega
  rw [now, amount, Nat.add_zero] at count
  exact was (UInt64.toNat_inj.mp count.symm)

private theorem received (d : Attempt dispatch op n) (ok : d.ok) (links : Linked d.pid d.c)
    (p : Pubkey) {l : UInt64}
    (count : (d.after.acctOrEmpty p).lamports.toNat = (d.c.acctOrEmpty p).lamports.toNat + l.toNat)
    (eq : d.after.acctOrEmpty p = { d.c.acctOrEmpty p with lamports := (d.after.acctOrEmpty p).lamports })
    (funded : l ≠ 0) : Frame d.pid d.c d.committed p := by
  have up : (d.after.acctOrEmpty p).lamports ≠ 0 := by
    intro h
    have : l.toNat ≠ 0 := fun x => funded (UInt64.toNat_inj.mp x)
    rw [h] at count
    simp at count
    omega
  have e := (d.after_survivor ok up).symm.trans eq
  exact stable links ((congrArg ChainAcct.data e).trans rfl) ((congrArg ChainAcct.owner e).trans rfl)
    (fun _ => (d.after_survivor ok up) ▸ up)

private theorem committedData (d : Attempt dispatch op n) (ok : d.ok) (p : Pubkey)
    (live : (d.c.acctOrEmpty p).lamports ≠ 0)
    (eq : d.after.acctOrEmpty p = { d.c.acctOrEmpty p with data := (d.after.acctOrEmpty p).data }) :
    d.committed.acctOrEmpty p = d.after.acctOrEmpty p :=
  (d.after_survivor ok (show (d.after.acctOrEmpty p).lamports ≠ 0 by rw [eq]; exact live)).symm

private theorem update (d : Attempt dispatch op n) (ok : d.ok) (p : Pubkey) {a : Nat}
    (sz : (d.c.acctOrEmpty p).data.size = a)
    (only : (d.c.acctOrEmpty p).lamports ≠ 0 ∧
      d.after.acctOrEmpty p = { d.c.acctOrEmpty p with data := (d.after.acctOrEmpty p).data } ∧
      (d.after.acctOrEmpty p).data.size = (d.c.acctOrEmpty p).data.size)
    (np : a ≠ GovProposal.size.toNat) (nr : a ≠ GovRealm.size.toNat)
    (nm : a ≠ Percolator.Rec.Market.size.toNat) (ni : a ≠ IncentiveConfig.size.toNat) :
    Frame d.pid d.c d.committed p := by
  have h := committedData d ok p only.1 only.2.1
  exact sized sz ((congrArg (fun x : ChainAcct => x.data.size) h).trans (only.2.2.trans sz)) np nr np nm ni

/-- A ticket has the same byte count as a proposal. Check its discriminator before and after. -/
private theorem ticket (d : Attempt dispatch op n) (ok : d.ok) (p : Pubkey) {tag : UInt32}
    (r : IsRecord (d.c.acctOrEmpty p) d.pid Ticket.size tag)
    (only : (d.c.acctOrEmpty p).lamports ≠ 0 ∧
      d.after.acctOrEmpty p = { d.c.acctOrEmpty p with data := (d.after.acctOrEmpty p).data } ∧
      (d.after.acctOrEmpty p).data.size = (d.c.acctOrEmpty p).data.size)
    (mark : byteArrayReadU32 (d.after.acctOrEmpty p).data 0 = Ticket.marker)
    (ne : tag ≠ PROPOSAL) : Frame d.pid d.c d.committed p := by
  have kept := committedData d ok p only.1 only.2.1
  have tagNow : byteArrayReadU32 (d.committed.acctOrEmpty p).data 0 = Ticket.marker := by rw [kept]; exact mark
  have sz : (d.committed.acctOrEmpty p).data.size = Ticket.size.toNat := by rw [kept, only.2.2, r.2.2.1]
  exact outside (fun a => ne (r.2.2.2.symm.trans a.2.2.2))
    (fun a => (by decide : Ticket.size.toNat ≠ GovRealm.size.toNat) (r.2.2.1.symm.trans a.2.2.1))
    (fun a => (by decide : Ticket.marker ≠ PROPOSAL) (tagNow.symm.trans a.2.2))
    (extSize sz (by decide) (by decide))

private theorem changed (d : Attempt dispatch op n) (links : Linked d.pid d.c)
    {ks : List Pubkey} (only : d.OnlyChanges ks)
    (each : ∀ p ∈ ks, Frame d.pid d.c d.committed p) : Change d.pid d.c d.committed := by
  apply frame links
  intro p
  by_cases h : p ∈ ks
  · exact each p h
  exact same links (only p h)

theorem op8 (d : Audit.BooksTerms.Call) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨new, paid, _, only, _⟩ := BooksTerms.effect d ok
  apply changed d links only
  intro p mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact paying links paid.1 paid.2 (BooksTerms.payerEmpty d ok)
  · exact sized new.1.2 new.2.2.1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem op10 (d : Audit.Custody.Create) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨_, _, _, _, _, _, _, new, paid, _, _, only⟩ := CustodyCreate.created.2 d ok
  apply changed d links only
  intro p mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact paying links paid.1 paid.2 (CustodyCreate.payerEmpty d ok)
  · exact sized new.1.2 new.2.2.1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem op15 (d : Audit.Books.Start) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨⟨_, a⟩, _, ⟨_, b⟩, ⟨_, c⟩, _⟩ := (Books.openBooksOnlyIf.2 d ok).2.2.1
  obtain ⟨_, only, x, y, z, _⟩ := Books.openBooksEffect d ok
  apply changed d links only
  intro p mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact update d ok d.decision.key a.2.2.1 x (by decide) (by decide) (by decide) (by decide)
  · exact update d ok d.yes.key b.2.2.1 y (by decide) (by decide) (by decide) (by decide)
  · exact update d ok d.no.key c.2.2.1 z (by decide) (by decide) (by decide) (by decide)

theorem op16 (d : Audit.Place.Call) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨⟨_, b⟩, ⟨_, a⟩, ⟨_, t⟩, _⟩ := (Place.onlyIf.2 d ok).2.2.1
  obtain ⟨_, only, x, y, z, _⟩ := Place.effect d ok
  apply changed d links only
  intro p mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact update d ok d.book.key b.2.2.1 x (by decide) (by decide) (by decide) (by decide)
  · exact update d ok d.position.key a.2.2.1 y (by decide) (by decide) (by decide) (by decide)
  · exact ticket d ok d.ticket.key t z (Place.markerAfter d ok) (by decide)

theorem op17 (d : Audit.Books.SealCall) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  have a := (Books.sealBookOnlyIf.2 d ok).2.2.1.1.2
  obtain ⟨_, only, x, _⟩ := Books.sealBookEffect d ok
  apply changed d links only
  intro p mem
  rw [List.mem_singleton] at mem
  subst p
  exact update d ok d.book.key a.2.2.1 x (by decide) (by decide) (by decide) (by decide)

theorem op18 (d : Audit.Books.Combine) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  have a := (Books.combineBooksOnlyIf.2 d ok).2.2.1.1.2
  obtain ⟨_, only, x, _⟩ := Books.combineBooksEffect d ok
  apply changed d links only
  intro p mem
  rw [List.mem_singleton] at mem
  subst p
  exact update d ok d.decision.key a.2.2.1 x (by decide) (by decide) (by decide) (by decide)

theorem op20 (d : Audit.Post.Call) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨_, ⟨_, a⟩, ⟨_, t⟩, _, _, _, b⟩ := (Post.onlyIf.2 d ok).2.2.2.1
  obtain ⟨_, only, x, y, z, _⟩ := Post.effect d ok
  apply changed d links only
  intro p mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact update d ok d.position.key a.2.2.1 x (by decide) (by decide) (by decide) (by decide)
  · exact ticket d ok d.ticket.key t y (Post.markerAfter d ok) (by decide)
  · exact update d ok d.config.key b.2.2.1 z (by decide) (by decide) (by decide) (by decide)

open Challenge.Unused in
theorem op23 (d : Audit.Release.Unused) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨_, _, _, ⟨_, _, specs, _⟩, _, _, wrote⟩ := Release.unusedReturned d ok
  have ses := ((d.sat_record decision (Session.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.head _))).2.2
  have cfg := ((d.sat_record config (Reward.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.tail _ (.tail _ (.head _))))).2.2
  apply allWrites links notSystem wrote
  intro p listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact smallWrite ses.2.2.1 (by decide) (by decide) (by decide) (by decide)
  · exact smallWrite cfg.2.2.1 (by decide) (by decide) (by decide) (by decide)

open Challenge.Remainder in
theorem op25 (d : Audit.Release.Remainder) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨_, _, _, ⟨_, _, specs, _⟩, _, _, wrote⟩ := Release.childReturned d ok
  have ses := ((d.sat_record decision (Session.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.head _))).2.2
  have cfg := ((d.sat_record config (Reward.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.tail _ (.tail _ (.head _))))).2.2
  apply allWrites links notSystem wrote
  intro p listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact smallWrite ses.2.2.1 (by decide) (by decide) (by decide) (by decide)
  · exact smallWrite cfg.2.2.1 (by decide) (by decide) (by decide) (by decide)

theorem op26 (d : Audit.Preparation.Make 26) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨_, _, _, new, live, paid, _, mark, _, only⟩ := Preparation.effect.1 d ok
  apply changed d links only
  intro p mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact paying links paid.1 paid.2 (Preparation.payerEmpty false d ok)
  · have committed : d.committed.acctOrEmpty d.cell.key = d.cell.new := (d.after_survivor ok live).symm
    refine outside (fun h => notSystem (h.2.1.symm.trans new.1.1)) (fun h => notSystem (h.2.1.symm.trans new.1.1))
      ?_ (extSize new.2.2.1 (by decide) (by decide))
    intro h
    have wrong := h.2.2
    rw [committed] at wrong
    exact (by decide : Prepared.marker ≠ PROPOSAL) (mark.symm.trans wrong)

theorem op27 (d : Audit.Preparation.Make 27) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨_, _, _, new, live, paid, _, mark, _, only⟩ := Preparation.effect.2.1 d ok
  apply changed d links only
  intro p mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact paying links paid.1 paid.2 (Preparation.payerEmpty true d ok)
  · have committed : d.committed.acctOrEmpty d.cell.key = d.cell.new := (d.after_survivor ok live).symm
    refine outside (fun h => notSystem (h.2.1.symm.trans new.1.1)) (fun h => notSystem (h.2.1.symm.trans new.1.1))
      ?_ (extSize new.2.2.1 (by decide) (by decide))
    intro h
    have wrong := h.2.2
    rw [committed] at wrong
    exact (by decide : Prepared.marker ≠ PROPOSAL) (mark.symm.trans wrong)


private theorem closed {tag : UInt32} (was : byteArrayReadU32 (c.acctOrEmpty k).data 0 = tag)
    (now : (m.acctOrEmpty k).data.size = 0) (p : tag ≠ PROPOSAL)
    (r : tag ≠ Percolator.GovernanceModule.GOV_REALM_MAGIC) : Frame gov c m k :=
  outside (fun h => p (was.symm.trans h.2.2.2)) (fun h => r (was.symm.trans h.2.2.2))
    (fun h => (by decide : 0 ≠ GovProposal.size.toNat) (now.symm.trans h.2.1))
    (extSize now (by decide) (by decide))

theorem op28 (d : Audit.Preparation.Drop) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨_, _, tag, _, done, sum, paid, only⟩ := Preparation.effect.2.2 d ok
  have cell := ((Preparation.onlyIf.2.2.2 d ok).1.specs _ (.head _)).lamports rfl
  apply changed d links only
  intro p mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact closed tag done.2.1 (by decide) (by decide)
  · exact received d ok links d.payer.key sum paid cell

theorem op29 (d : Audit.Cleanup.Receipt) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨⟨_, t⟩, ⟨_, b⟩, _⟩ := (Cleanup.promises.1.2.2.1 d ok).2.2.1
  obtain ⟨_, done, sum, paid, only, book, _⟩ := Cleanup.ticketEffect d ok
  apply changed d links only
  intro p mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact closed t.2.2.2 done.2.1 (by decide) (by decide)
  · exact update d ok d.book.key b.2.2.1 book (by decide) (by decide) (by decide) (by decide)
  · exact received d ok links d.payer.key sum paid t.1

theorem op30 (d : Audit.Cleanup.Ledger) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  have b := (Cleanup.promises.1.2.2.2 d ok).2.2.1.1.2
  obtain ⟨_, done, sum, paid, only⟩ := Cleanup.bookEffect d ok
  apply changed d links only
  intro p mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact closed b.2.2.2 done.2.1 (by decide) (by decide)
  · exact received d ok links d.payer.key sum paid b.1

end Percolator.Conditional.Proofs.ReachableOrdinary
