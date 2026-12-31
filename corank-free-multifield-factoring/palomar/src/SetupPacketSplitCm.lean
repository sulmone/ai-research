module

public import BitTapeTreeStep
public import BitTapePair
public import BitTapeExpand
import all BitTapeTreeStep
import all BitTapePair
import all BitTapeExpand

public section

/-! Split the fresh setup packet into the address header, the fixed
coefficient seed, and the field counter in binary. -/
noncomputable section
namespace SetupPacketSplitCm

open BitTape BitXCode BitYCost
open BitTape.Compact (bin)
open TreeIO (tape token word width)

set_option maxRecDepth 32000
set_option maxHeartbeats 4200000

private def encode (p : T) : T :=
  .app (.literal (.pair TreeIO.write .nil)) (.mk p (.literal .nil))

private def parse := T.app (.literal (.pair TreeIO.parse .nil)) T.env.fst

private def firstBody : T :=
  let packet := T.arg.fst
  let pair := T.mk packet.fst packet.snd.fst
  .mk (encode pair) packet.snd.snd

private def secondBody : T :=
  .mk (encode T.arg.fst.fst) (encode T.arg.fst.snd)

def firstCode : T := .app (.lam firstBody) parse
def secondCode : T := .app (.lam secondBody) parse

@[expose] def firstVisits (header seed : T) (fields : ℕ) :=
  40 * width (.pair header (.pair seed (num fields))) + 40 * width (.pair header seed) + 60

@[expose] def secondVisits (header seed : T) := 40 * width (.pair header seed) + 40 * width header + 40 * width seed + 60

private theorem parse_run (data : T) :
    Within parse (BitXCursor.Heap.inputCode (token data) 0 []) (.pair data .nil) (40 * width data + 4) := by
  let ρ := BitXCursor.Heap.inputCode (token data) 0 []
  have a : Within T.env.fst ρ (num (token data)) 2 := Within.env.left
  rw [TreeIO.number] at a
  have read := TreeIO.reads data [] .nil
  rw [List.append_nil] at read
  exact (Within.app Within.literal a read).mono (by omega)

theorem first_run (header seed : T) (fields : ℕ) :
    Within firstCode (BitXCursor.Heap.inputCode (token (.pair header (.pair seed (num fields)))) 0 [])
      (.pair (num (token (.pair header seed))) (num fields)) (firstVisits header seed fields) := by
  let data := T.pair header (.pair seed (num fields))
  let ctx := TreeIO.frame firstBody (.pair data .nil) (BitXCursor.Heap.inputCode (token data) 0 [])
  have a : Within .arg ctx (.pair data .nil) 2 := Within.arg
  have pair := a.left.left.mk a.left.right.left
  have written := TreeIO.writes (.pair header seed) [] .nil
  rw [List.append_nil, ← TreeIO.number] at written
  have out := Within.app Within.literal (pair.mk Within.literal) written
  have done : Within firstBody ctx _ _ := out.mk a.left.right.right
  exact (Within.app Within.lam (parse_run data) done).mono (by unfold firstVisits data; omega)

theorem second_run (header seed : T) :
    Within secondCode (BitXCursor.Heap.inputCode (token (.pair header seed)) 0 [])
      (.pair (num (token header)) (num (token seed))) (secondVisits header seed) := by
  let data := T.pair header seed
  let ctx := TreeIO.frame secondBody (.pair data .nil) (BitXCursor.Heap.inputCode (token data) 0 [])
  have a : Within .arg ctx (.pair data .nil) 2 := Within.arg
  have wh := TreeIO.writes header [] .nil
  have ws := TreeIO.writes seed [] .nil
  rw [List.append_nil, ← TreeIO.number] at wh ws
  have h := Within.app Within.literal (a.left.left.mk Within.literal) wh
  have s := Within.app Within.literal (a.left.right.mk Within.literal) ws
  have done : Within secondBody ctx _ _ := h.mk s
  exact (Within.app Within.lam (parse_run data) done).mono (by unfold secondVisits data; omega)


inductive Tape where
  | packet | middle | count | header | seed | fuel
  deriving DecidableEq

@[expose] instance : Fintype Tape :=
  ⟨{.packet, .middle, .count, .header, .seed, .fuel}, by intro i; cases i <;> simp⟩

@[expose] def bank {A : Type} (packet middle count header seed fuel : A) : Tape → A
  | .packet => packet
  | .middle => middle
  | .count => count
  | .header => header
  | .seed => seed
  | .fuel => fuel

private def firstLink : Link Pair.Port Tape where
  toSlot | .x => some .packet | .arg => none | .first => some .middle | .second => some .count
  fromSlot | .packet => some .x | .middle => some .first | .count => some .second | _ => none
  forward := by intro i port eq; cases i <;> cases eq <;> rfl
  backward := by intro port i eq; cases port <;> cases eq <;> rfl

private def secondLink : Link Pair.Port Tape where
  toSlot | .x => some .middle | .arg => none | .first => some .header | .second => some .seed
  fromSlot | .middle => some .x | .header => some .first | .seed => some .second | _ => none
  forward := by intro i port eq; cases i <;> cases eq <;> rfl
  backward := by intro port i eq; cases port <;> cases eq <;> rfl

private def expandLink : Link Bool Tape where
  toSlot | false => some .count | true => some .fuel
  fromSlot | .count => some false | .fuel => some true | _ => none
  forward := by intro i port eq; cases i <;> cases eq <;> rfl
  backward := by intro port i eq; cases port <;> cases eq <;> rfl

def block := ((firstLink.subcall (Pair.block firstCode)).seq
  (secondLink.subcall (Pair.block secondCode))).seq (expandLink.subcall Expand.block)

def price (header seed : T) (fields : ℕ) :=
  let config := token (.pair header (.pair seed (num fields)))
  let mid := token (.pair header seed)
  Pair.cost config 0 (BitZGate.fuel firstCode config 0 (firstVisits header seed fields)) mid fields + 1 +
    Pair.cost mid 0 (BitZGate.fuel secondCode mid 0 (secondVisits header seed)) (token header) (token seed) +
      1 + Expand.price fields.size fields

theorem exec (header seed : T) (fields : ℕ) :
    let config := tape (.pair header (.pair seed (num fields)))
    block.Exec (bank config [] [] [] [] [])
      (bank config (tape (.pair header seed)) (bin fields) (tape header) (tape seed) (Arena.tally fields))
      (price header seed fields) := by
  intro config
  let mid := tape (.pair header seed)
  have split := firstLink.subrun (Pair.exec (first_run header seed fields))
    (m := bank config [] [] [] [] [])
    (s := bank config mid (bin fields) [] [] [])
    (by intro i; cases i <;> first | rfl | exact TreeIO.bin_token _)
    (by intro i; cases i <;> first | rfl | exact TreeIO.bin_token _)
    (by intro i u; cases i <;> first | rfl | cases u)
  have ready := secondLink.subrun (Pair.exec (second_run header seed))
    (m := bank config mid (bin fields) [] [] [])
    (s := bank config mid (bin fields) (tape header) (tape seed) [])
    (by intro i; cases i <;> first | rfl | exact TreeIO.bin_token _)
    (by intro i; cases i <;> first | rfl | exact TreeIO.bin_token _)
    (by intro i u; cases i <;> first | rfl | cases u)
  have expand := expandLink.subrun (Expand.exec (Nat.lt_size_self fields))
    (m := bank config mid (bin fields) (tape header) (tape seed) [])
    (s := bank config mid (bin fields) (tape header) (tape seed) (Arena.tally fields))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i u; cases i <;> first | rfl | cases u)
  exact (split.seq ready).seq expand

end SetupPacketSplitCm

#print axioms SetupPacketSplitCm.exec
