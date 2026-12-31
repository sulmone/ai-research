module

public import CompletedPrivatePrefixCm
public import BitYPrePrimitives
import all BitYPrePrimitives

public section

/-! Compare the actual completed private count with the required count
before the sparse mark reader can run. -/
noncomputable section
namespace CompletedPrivateQuotaGateCm

open BitTape BitXCode BitYCost

abbrev Tape := CompletedPrivatePrefixCm.Tape ⊕ Bool

private def test : T := .app (.app leCode T.env.snd.fst) T.env.fst

private def program : T :=
  .mk (.literal (num 0)) (.branch test (.literal (num 0)) (.literal (num 1)))

private def fee (retained target : ℕ) := 38 * min target.size retained.size + 50

private theorem counted (retained target : ℕ) :
    Within program (BitXCursor.Heap.inputCode retained target [])
      (.pair (num 0) (num (decide (target ≤ retained)).toNat)) (fee retained target) := by
  let ρ := BitXCursor.Heap.inputCode retained target []
  have n : Within T.env.fst ρ (num retained) 2 := Within.env.left
  have q : Within T.env.snd.fst ρ (num target) 3 := Within.env.right.left
  have met : Within test ρ (.bit (decide (target ≤ retained)))
      (3+2+38*min target.size retained.size+37) := BitYPre.le_apply q n
  by_cases h : target ≤ retained
  · rw [decide_eq_true h] at met ⊢
    exact (Within.literal.mk (met.yes Within.literal)).mono (by unfold fee; omega)
  · rw [decide_eq_false h] at met ⊢
    exact (Within.literal.mk (met.no Within.literal)).mono (by unfold fee; omega)

private def port : Link Pair.Port Tape where
  toSlot
    | .x => some (.inl .count)
    | .arg => some (.inr false)
    | .first => none
    | .second => some (.inr true)
  fromSlot
    | .inl .count => some .x
    | .inr false => some .arg
    | .inr true => some .second
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i|b) j h
    · cases i <;> cases h
      rfl
    · cases b <;> cases h <;> rfl

private def filterLink : Link CompletedPrivatePrefixCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

@[expose] def bank (s : Store CompletedPrivatePrefixCm.Tape Cell) (target ready : List Cell) : Store Tape Cell
  | .inl i => s i
  | .inr false => target
  | .inr true => ready

@[expose] def ready : Tape := .inr true

@[expose] def passed (v : View Tape Cell) : Bool := v ready == some (.bit true)

def check := port.subcall (Pair.block program)

def block := (filterLink.drawSub CompletedPrivatePrefixCm.block).seq check.draw

def price (n q : ℕ) :=
  Pair.cost n q (BitZGate.fuel program n q (fee n q)) 0 (decide (q ≤ n)).toNat

theorem check_exec (s : Store CompletedPrivatePrefixCm.Tape Cell) (n q : ℕ)
    (literalCount : s .count = Compact.bin n) :
    check.Exec (bank s (Compact.bin q) [])
      (bank s [] (Compact.bin (decide (q ≤ n)).toNat)) (price n q) := by
  have checked := Pair.exec (counted n q)
  exact port.subrun checked
    (by intro i; cases i <;> first | rfl | exact literalCount.symm)
    (by intro i; cases i <;> first | rfl | exact literalCount.symm)
    (by rintro (_|b) e; rfl; cases b <;> cases e)

theorem exec (entries : List CompletedPrivatePrefixCm.Entry) (q : ℕ) :
    let n := (CompletedPrivatePrefixCm.retained entries).length
    block.Exec (bank (CompletedPrivatePrefixCm.input entries) (Compact.bin q) [])
      (bank (CompletedPrivatePrefixCm.output entries) [] (Compact.bin (decide (q ≤ n)).toNat))
      [] (CompletedPrivatePrefixCm.price entries + 1 + price n q) := by
  intro n
  let counted := CompletedPrivatePrefixCm.output entries
  have filtered := filterLink.drawRun (CompletedPrivatePrefixCm.exec entries)
    (m := bank (CompletedPrivatePrefixCm.input entries) (Compact.bin q) []) (s := bank counted (Compact.bin q) [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|b) h
      · cases h
      · cases b <;> rfl)
  have quota := check_exec counted n q rfl
  exact filtered.seq quota.draw

theorem gate_value (s : Store CompletedPrivatePrefixCm.Tape Cell) (q n : ℕ) :
    passed (peek (bank s [] (Compact.bin (decide (q ≤ n)).toNat))) = decide (q ≤ n) := by
  by_cases h : q ≤ n
  · rw [decide_eq_true h]
    rfl
  · rw [decide_eq_false h]
    rfl

end CompletedPrivateQuotaGateCm

#print axioms CompletedPrivateQuotaGateCm.exec
#print axioms CompletedPrivateQuotaGateCm.gate_value
