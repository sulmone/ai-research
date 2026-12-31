module

public import CompactSourcePlanCm
public import Wave3GCompactProbeMount

public section

/-! Read the exact count of the Main vector from the settled compact
probe book. Both the vector and its original book remain available. -/
noncomputable section
namespace MainSettledProbeCountCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (frame state)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open BitTape.Probe.Cache (vec item cons)
open BitYPre (succ_apply)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

@[expose] def countBody : T :=
  let rest := T.app .self T.arg.snd.snd
  .branch .arg (.literal (num 0)) (T.app succCode rest)

@[expose] def countFee : ℕ → ℕ
  | 0 => 6
  | n+1 => countFee n + 15*n.size + 24

theorem count_call {m : ℕ} (f : Fin m → T) (ρ : T) :
    Within countBody (frame countBody (vec f) ρ) (num m) (countFee m) := by
  induction m with
  | zero => exact (Within.arg.no Within.literal).mono (by decide)
  | succ m ih =>
    have shape : vec f = cons (f 0) (vec fun j => f j.succ) := by
      rw [vec, List.ofFn_succ]
      rfl
    rw [shape]
    let e := frame countBody (cons (f 0) (vec fun j => f j.succ)) ρ
    have arg : Within .arg e (cons (f 0) (vec fun j => f j.succ)) 2 := .arg
    have rest := Within.app Within.self arg.right.right (ih (fun j => f j.succ))
    exact (arg.yes (a:=T.literal (num 0)) (succ_apply rest)).mono (by simp only [countFee]; omega)

theorem count_bound (m : ℕ) : countFee m ≤ (m+1)*(15*m.size+30) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have size : m.size ≤ (m+1).size := Nat.size_le_size (Nat.le_succ m)
    have rate := Nat.mul_le_mul_left (m+1) (show 15*m.size+30 ≤ 15*(m+1).size+30 by omega)
    simp only [countFee, Nat.add_mul, Nat.one_mul] at *
    omega

@[expose] def mainVector (book : T) : T := book.left.left.right.left

@[expose] def countPacket (book : T) (m : ℕ) : T := .pair book (.pair (mainVector book) (num m))

private def body : T :=
  let main := T.arg.fst.fst.snd.fst
  let count := T.app (.lam countBody) main
  (T.arg.mk (main.mk count)).mk (.literal (.bit true))

def program := T.pair body .nil
def block := TreeIO.body program

variable {N m : ℕ} {n : FieldSlot m → ℕ}
variable (P : ∀ i, Proposal N (n i)) (x : LateUniformProbeFamily.Tuple P)

@[expose] def raw : T := Wave3GCompactProbeMount.encoded P (some x)

@[expose] def count (P : ∀ i, Proposal N (n i)) := NativeProbeIdealField.count (P none)

theorem vector_exact :
    mainVector (raw P x) = vec (fun i => item (x none i)) := by rfl

theorem counted :
    Call program (raw P x) (.pair (countPacket (raw P x) (count P)) (.bit true))
      (countFee (count P) + 32) := by
  apply Call.body
  let ρ := frame body (raw P x) .nil
  have arg : Within .arg ρ (raw P x) 2 := .arg
  have vector := arg.left.left.right.left
  have read := Within.app Within.lam vector (count_call (fun i => item (x none i)) ρ)
  exact ((arg.mk (vector.mk read)).mk (Within.literal (y:=T.bit true))).mono (by unfold count; omega)

theorem run :
    block.Exec (state (raw P x) true) (state (countPacket (raw P x) (count P)) true)
      (TreeIO.bill program (raw P x) (countPacket (raw P x) (count P)) true (countFee (count P)+32)) :=
  TreeIO.one (counted P x)

end MainSettledProbeCountCm

#print axioms MainSettledProbeCountCm.run
