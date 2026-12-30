import Lean
import Percolator.Verify.FutarchyProjection

/-!
Replay the writable account pairs exported from committed CPI instructions.
Each line is one JSON object with pid, op and pairs. This tests the actual
Lean snapshot predicate. The exporter supplies the correspondence between
the snapshots and the recorded transactions. The history theorem does not
use the exported examples.
-/
set_option autoImplicit false

namespace FutarchyFrameReplay
open LeanSVM LeanSVM.Verify Percolator.Futarchy.GovernanceBridge

private def byte (j : Lean.Json) : Except String UInt8 := do
  let n ← j.getNat?
  if n ≥ 256 then throw "byte outside 0..255"
  return n.toUInt8

private def bytes (j : Lean.Json) : Except String ByteArray := do
  let values ← j.getArr?
  let mut data := ByteArray.empty
  for v in values do
    data := data.push (← byte v)
  return data

private def pubkey (j : Lean.Json) : Except String Pubkey := do
  let data ← bytes j
  unless data.size == 32 do throw "expected a 32-byte public key"
  return byteArrayReadPubkey data 0

private def account (key : Pubkey) (j : Lean.Json) : Except String ChainAcct := do
  let owner ← pubkey (← j.getObjVal? "owner")
  let data ← bytes (← j.getObjVal? "data")
  let balance ← (← j.getObjVal? "lamports").getNat?
  if balance ≥ 2 ^ 64 then throw "lamports outside UInt64"
  return { key, owner, data, lamports := balance.toUInt64 }

private def blank : Chain := { accts := fun _ => none }

private def put (c : Chain) (a : ChainAcct) : Chain where
  accts := fun k => if a.key = k then some a else c.accts k
  keysConsistent := by
    intro k b found
    change (if a.key = k then some a else c.accts k) = some b at found
    by_cases same : a.key = k
    · rw [ite_eq_left same] at found
      exact (Option.some.inj found) ▸ same
    · rw [ite_eq_right same] at found
      exact c.keysConsistent k b found

private def replay (line : String) : Except String (UInt8 × Nat) := do
  let j ← Lean.Json.parse line
  let pid ← pubkey (← j.getObjVal? "pid")
  let op ← byte (← j.getObjVal? "op")
  unless replayRows.contains op do throw s!"opcode {op} is outside the replay set"
  let pairs ← (← j.getObjVal? "pairs").getArr?
  if pairs.isEmpty then throw "no writable accounts"
  let mut metas : List TxAccMeta := []
  let mut before := blank
  let mut after := blank
  for pair in pairs do
    let key ← pubkey (← pair.getObjVal? "key")
    if metas.any (fun m => m.key == key) then throw "duplicate writable key"
    metas := ⟨key, true⟩ :: metas
    before := put before (← account key (← pair.getObjVal? "before"))
    after := put after (← account key (← pair.getObjVal? "after"))
  let snapshot : Snapshot := ⟨before, metas.reverse, ByteArray.mk #[op], after⟩
  unless checkSnapshot pid snapshot do throw s!"opcode {op} exposes a writable governance record"
  return (op, pairs.size)

/-- Reject both loss of an existing realm and introduction of a proposal.
    Keep these independent of the exporter and its test fixtures. -/
private def controls : Bool :=
  let pid : Pubkey := ⟨1, 2, 3, 4⟩
  let key : Pubkey := ⟨5, 6, 7, 8⟩
  let realm : ChainAcct := { key, owner := pid, lamports := 1, data := ByteArray.mk (#[71, 86, 82, 76] ++ Array.replicate 84 0) }
  let proposal : ChainAcct := { key, owner := pid, lamports := 1, data := ByteArray.mk (#[71, 86, 82, 80] ++ Array.replicate 140 0) }
  let accepts := fun a b => checkSnapshot pid ⟨a, [⟨key, true⟩], ByteArray.mk #[3], b⟩
  accepts blank blank && !(accepts (put blank realm) blank) && !(accepts blank (put blank proposal))

def run (path : System.FilePath) : IO UInt32 := do
  unless controls do
    IO.eprintln "Governance snapshot controls failed"
    return 1
  IO.FS.withFile path .read fun file => do
    let mut count := 0
    let mut pairs := 0
    let mut ops : List UInt8 := []
    repeat
      let line ← file.getLine
      if line.isEmpty then break
      match replay line with
      | .error reason =>
        IO.eprintln s!"{path}:{count + 1}: {reason}"
        return 1
      | .ok (op, n) =>
        count := count + 1
        pairs := pairs + n
        unless ops.contains op do ops := op :: ops
    if count == 0 then
      IO.eprintln "Empty CPI replay"
      return 1
    let missing := replayRows.filter (fun op => !ops.contains op)
    unless missing.isEmpty do
      IO.eprintln s!"No committed frames for opcodes {repr missing}"
      return 1
    IO.println s!"PASS {count} CPI frames, {pairs} writable pairs, {ops.length} unique opcodes {repr ops.reverse}"
    return 0

end FutarchyFrameReplay

def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "Usage: lake env lean --run scripts/FutarchyFrameReplay.lean build/futarchy-frames.jsonl"
    return 1
  FutarchyFrameReplay.run path
