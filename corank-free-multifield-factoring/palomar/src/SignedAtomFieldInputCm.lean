/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedFieldOccurrenceExpandCm
public import TreeNumericPortCm

public section

/-! A selected signed atom supplies its reached magnitude counter
and one physical occurrence to the ordered field word producer. -/
noncomputable section
namespace SignedAtomFieldInputCm

open BitTape BitXCode BitYCost
open ExpandedSignedSplitCm (SignedAtom signedAtomTree)
open PhysicalSignedPeelingCm (atomTree)
open SignedFieldOccurrenceExpandCm (tree)

set_option maxHeartbeats 930000
set_option maxRecDepth 29000

@[expose] def occurrence (e : SignedAtom) : ExpandedSignedFieldPacketCm.Occurrence :=
  (e.1, decide (e.2 < 0))

@[expose] def tagged (e : SignedAtom) := SignedAtomMultiplicityCm.output (atomTree e.1) e.2

private def parsed : T := .fst (.app (.literal (.pair TreeIO.parse .nil)) (.fst .env))
private def takeCount : T := .mk T.arg.snd.fst (.literal (num 0))
def countCode : T := .app (.lam takeCount) parsed
@[expose] def countVisits (e : SignedAtom) := 40 * TreeIO.width (tagged e) + 40

private theorem count_counted (e : SignedAtom) :
    Within countCode (BitXCursor.Heap.inputCode (TreeIO.token (tagged e)) 0 [])
      (.pair (num e.2.natAbs) (num 0)) (countVisits e) := by
  let env := BitXCursor.Heap.inputCode (TreeIO.token (tagged e)) 0 []
  have tok : Within (.fst .env) env (num (TreeIO.token (tagged e))) 2 := Within.env.left
  rw [TreeIO.number] at tok
  have decoded := TreeIO.reads (tagged e) [] .nil
  rw [List.append_nil] at decoded
  have raw := (Within.app Within.literal tok decoded).left
  have arg : Within T.arg (TreeIO.frame takeCount (tagged e) env) (tagged e) 2 := Within.arg
  have out : Within takeCount (TreeIO.frame takeCount (tagged e) env)
      (.pair (num e.2.natAbs) (num 0)) 6 := arg.right.left.mk Within.literal
  exact (Within.app Within.lam raw out).mono (by unfold countVisits; omega)

private def extract : T := (T.arg.fst.mk T.arg.snd.snd).mk (.literal (.bit true))
def occurrenceCode : T := .pair extract .nil

private theorem occurrence_counted (e : SignedAtom) :
    Call occurrenceCode (tagged e) (.pair (tree (occurrence e)) (.bit true)) 10 := by
  apply Call.body
  have arg : Within T.arg (TreeIO.frame extract (tagged e) .nil) (tagged e) 2 := Within.arg
  exact (arg.left.mk arg.right.right).mk Within.literal

abbrev Tape := Pair.Port ⊕ Unit

@[expose] def countAt : Tape := .inr ()
@[expose] def treeAt : Tape := .inl .x

@[expose] def bank (pair : Store Pair.Port Cell) (count : List Cell) : Store Tape Cell
  | .inl i => pair i
  | .inr _ => count

private def toTree : Link Pair.Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (_|_) i h <;> cases h
    rfl

private def takeMagnitude : Link Pair.Port Tape where
  toSlot
    | .x => some (.inl .x)
    | .arg => some (.inl .arg)
    | .first => some countAt
    | .second => none
  fromSlot
    | .inl .x => some .x
    | .inl .arg => some .arg
    | .inr () => some .first
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (p|u) i h
    · cases p <;> cases h <;> rfl
    · cases u
      cases h
      rfl

def block := ((toTree.subcall (TreeIO.body SignedAtomMultiplicityCm.program)).seq
  (takeMagnitude.subcall (Pair.block countCode))).seq (toTree.subcall (TreeIO.body occurrenceCode))

def price (e : SignedAtom) :=
  TreeIO.bill SignedAtomMultiplicityCm.program (signedAtomTree e) (tagged e) true
    (SignedAtomMultiplicityCm.visits e.2) + 1 +
    Pair.cost (TreeIO.token (tagged e)) 0 (BitZGate.fuel countCode (TreeIO.token (tagged e)) 0 (countVisits e))
      e.2.natAbs 0 + 1 + TreeIO.bill occurrenceCode (tagged e) (tree (occurrence e)) true 10

theorem exec (e : SignedAtom) :
    block.Exec (bank (TreeIO.state (signedAtomTree e) true) [])
      (bank (TreeIO.state (tree (occurrence e)) true) (Compact.bin e.2.natAbs)) (price e) := by
  let middle := (TreeIO.state (tagged e) true : Store Pair.Port Cell)
  have first := toTree.subrun (SignedAtomMultiplicityCm.physical (atomTree e.1) e.2)
    (m := bank (TreeIO.state (signedAtomTree e) true) []) (s := bank middle [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  have counted := Pair.exec (count_counted e)
  rw [Pair.input, Pair.output, TreeIO.bin_token] at counted
  have next := takeMagnitude.subrun counted
    (m := bank middle []) (s := bank middle (Compact.bin e.2.natAbs))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (i|u) h
      · cases i <;> rfl
      · cases u
        cases h)
  have last := toTree.subrun (TreeIO.one (occurrence_counted e))
    (m := bank middle (Compact.bin e.2.natAbs))
    (s := bank (TreeIO.state (tree (occurrence e)) true) (Compact.bin e.2.natAbs))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  exact (first.seq next).seq last

end SignedAtomFieldInputCm

#print axioms SignedAtomFieldInputCm.exec
