/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedFieldOccurrenceExpandCm
public import SignedFieldWordRouteCm
public import TreeNumericPortCm

public section

/-! Read the exact two point coordinates and denominator sign from
one physically expanded, stamped atom. -/
noncomputable section
namespace SignedOccurrencePointCm

open BitTape BitXCode BitYCost
open ExpandedSignedFieldPacketCm (Occurrence)
open SignedFieldOccurrenceExpandCm (tree)

set_option maxHeartbeats 800000
set_option maxRecDepth 29000

private def parsed : T := .fst (.app (.literal (.pair TreeIO.parse .nil)) (.fst .env))
private def point : T := T.arg.fst.snd.snd.snd.fst
private def flags : T := .mk (.literal (num 0))
  (.branch T.arg.snd (.literal (num 0)) (.literal (num 1)))

def pointCode : T := .app (.lam point) parsed
def signCode : T := .app (.lam flags) parsed

@[expose] def visits (o : Occurrence) := 40 * TreeIO.width (tree o) + 40

private theorem reads (o : Occurrence) :
    Within parsed (BitXCursor.Heap.inputCode (TreeIO.token (tree o)) 0 []) (tree o)
      (40 * TreeIO.width (tree o)+10) := by
  let env := BitXCursor.Heap.inputCode (TreeIO.token (tree o)) 0 []
  have tok : Within (.fst .env) env (num (TreeIO.token (tree o))) 2 := Within.env.left
  rw [TreeIO.number] at tok
  have decoded := TreeIO.reads (tree o) [] .nil
  rw [List.append_nil] at decoded
  exact (Within.app Within.literal tok decoded).left.mono (by omega)

private theorem point_counted (o : Occurrence) :
    Within pointCode (BitXCursor.Heap.inputCode (TreeIO.token (tree o)) 0 [])
      (.pair (num o.1.atom.point.1) (num o.1.atom.point.2)) (visits o) := by
  let env := BitXCursor.Heap.inputCode (TreeIO.token (tree o)) 0 []
  have a : Within T.arg (TreeIO.frame point (tree o) env) (tree o) 2 := Within.arg
  have coords : Within point (TreeIO.frame point (tree o) env)
      (.pair (num o.1.atom.point.1) (num o.1.atom.point.2)) 7 := a.left.right.right.right.left
  exact (Within.app Within.lam (reads o) coords).mono (by unfold visits; omega)

private theorem sign_counted (o : Occurrence) :
    Within signCode (BitXCursor.Heap.inputCode (TreeIO.token (tree o)) 0 [])
      (.pair (num 0) (num o.2.toNat)) (visits o) := by
  let env := BitXCursor.Heap.inputCode (TreeIO.token (tree o)) 0 []
  have a : Within T.arg (TreeIO.frame flags (tree o) env) (tree o) 2 := Within.arg
  have cond : Within T.arg.snd (TreeIO.frame flags (tree o) env) (.bit o.2) 3 := a.right
  have result : Within flags (TreeIO.frame flags (tree o) env)
      (.pair (num 0) (num o.2.toNat)) 7 := by
    cases h : o.2
    · rw [h] at cond
      exact Within.literal.mk (cond.no Within.literal)
    · rw [h] at cond
      exact Within.literal.mk (cond.yes Within.literal)
  exact (Within.app Within.lam (reads o) result).mono (by unfold visits; omega)

abbrev Tape := Pair.Port ⊕ Bool

@[expose] def bank (pair : Store Pair.Port Cell) (digit flag : List Cell) : Store Tape Cell
  | .inl p => pair p
  | .inr false => digit
  | .inr true => flag

private def pointLink : Link Pair.Port Tape where
  toSlot p := some (.inl p)
  fromSlot | .inl p => some p | _ => none
  forward := by intro p i h; cases h; rfl
  backward := by
    rintro (_|_) p h <;> cases h
    rfl

private def signLink : Link Pair.Port Tape where
  toSlot
    | .x => some (.inl .x)
    | .arg => some (.inl .arg)
    | .first => none
    | .second => some (.inr false)
  fromSlot
    | .inl .x => some .x
    | .inl .arg => some .arg
    | .inr false => some .second
    | _ => none
  forward := by intro p i h; cases p <;> cases h <;> rfl
  backward := by
    rintro (p|b) i h
    · cases p <;> cases h <;> rfl
    · cases b <;> cases h
      rfl

private def putSign (v : View Tape Cell) : Tape → Cmd Cell
  | .inr true => .push (.bit (v (.inr false) == some (.bit true)))
  | _ => .stay

def physical := ((pointLink.subcall (Pair.block pointCode)).seq
  (signLink.subcall (Pair.block signCode))).seq (Order.Control.one putSign)

def pointFee (o : Occurrence) :=
  Pair.cost (TreeIO.token (tree o)) 0
    (BitZGate.fuel pointCode (TreeIO.token (tree o)) 0 (visits o)) o.1.atom.point.1 o.1.atom.point.2

def signFee (o : Occurrence) :=
  Pair.cost (TreeIO.token (tree o)) 0
    (BitZGate.fuel signCode (TreeIO.token (tree o)) 0 (visits o)) 0 o.2.toNat

theorem exec (o : Occurrence) :
    let x := TreeIO.tape (tree o)
    let coords := Pair.setup x [] (Compact.bin o.1.atom.point.1) (Compact.bin o.1.atom.point.2)
    physical.Exec (bank (Pair.setup x [] [] []) [] [])
      (bank coords (Compact.bin o.2.toNat) [.bit o.2]) (pointFee o+1+signFee o+1+1) := by
  intro x coords
  have points := Pair.exec (point_counted o)
  rw [Pair.input, Pair.output, TreeIO.bin_token] at points
  have exactCoords := pointLink.subrun points (m := bank (Pair.setup x [] [] []) [] [])
    (s := bank coords [] []) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|i) h
      · cases h
      · cases i <;> rfl)
  have sign := Pair.exec (sign_counted o)
  rw [Pair.input, Pair.output, TreeIO.bin_token] at sign
  have exactSign := signLink.subrun sign (m := bank coords [] [])
    (s := bank coords (Compact.bin o.2.toNat) [])
    (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl)
    (by
      rintro (i|b) h
      · cases i <;> rfl
      · cases b
        · cases h
        · rfl)
  have tag := Order.Control.exec putSign (bank coords (Compact.bin o.2.toNat) [])
    (bank coords (Compact.bin o.2.toNat) [.bit o.2]) (by
      rintro (_|b)
      · rfl
      · cases b
        · rfl
        · cases o.2 <;> rfl)
  exact (exactCoords.seq exactSign).seq tag

end SignedOccurrencePointCm

#print axioms SignedOccurrencePointCm.exec
