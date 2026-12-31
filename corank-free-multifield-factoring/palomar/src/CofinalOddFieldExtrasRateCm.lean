/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOddArchiveRootReceiptCm

@[expose] public section

/-! Pay bad integer bits and actual book counts separately from the
Narrow field population and lower ideal cutoff. -/
noncomputable section
namespace CofinalOddFieldExtrasRateCm

open BitTape BitYBackend Filter
open NativeInitializedField (Proposal)
open CofinalOddPeeledColumnWeightCm (Geometry)
open CofinalActualOddColumnSupportCm (Fields)
open CofinalActualOddRankSurplusCm (Limits terminalExtras)

set_option autoImplicit false
set_option maxRecDepth 34500
set_option maxHeartbeats 6900000

structure AcceptedBook (N : ℕ) (g : Geometry) where
  n : ℕ
  field : Proposal N n
  exactDegree : g.degree=n+2
  exactBook : g.probes=NativeProbeIdealField.count field
  room : 2*(n+2) ≤ N.size
  height : ∀ i,(field.form i).natAbs ≤ N

theorem degree_bound {N : ℕ} {g : Geometry} (r : AcceptedBook N g) :
    g.poly.natDegree ≤ N.size := by
  rw [CofinalOddArchiveRootReceiptCm.degree,r.exactDegree]
  have room := r.room
  omega

theorem probe_bound {N : ℕ} {g : Geometry} (r : AcceptedBook N g) (large : 64 ≤ N.size) :
    g.probes ≤ N.size^8 :=
  r.exactBook.symm ▸ PhysicalProbeSourceLaw.singleCap r.field large r.room r.height

def limits (N : ℕ) (F : Fields) (bad : ℕ) (large : 64 ≤ N.size)
    (accepted : ∀ j∈F.narrowFields,AcceptedBook N (F.narrowField j))
    (budget : ∀ j∈F.narrowFields,(F.narrowField j).bad.natAbs.size ≤ bad) : Limits F :=
  ⟨N.size,bad,N.size^8,fun j h=>degree_bound (accepted j h),budget,
    fun j h=>probe_bound (accepted j h) large⟩

theorem terminal_budget {N : ℕ} (F : Fields) (a b : ℕ) (left : AcceptedBook N F.main) (right : AcceptedBook N F.wide)
    (large : 64 ≤ N.size) (mainBad : F.main.bad.natAbs.size ≤ a) (wideBad : F.wide.bad.natAbs.size ≤ b) :
    terminalExtras F≤2*(N.size^8+1)+(N.size+1)*(a+b) := by
  have mainWidth := degree_bound left
  have wideWidth := degree_bound right
  have mainProbe := probe_bound left large
  have wideProbe := probe_bound right large
  have mainBox := Nat.mul_le_mul (Nat.add_le_add_right mainWidth 1) mainBad
  have wideBox := Nat.mul_le_mul (Nat.add_le_add_right wideWidth 1) wideBad
  rw [Nat.mul_add,Nat.mul_add]
  unfold terminalExtras
  omega

theorem terminal_rate {X : ℕ→Type} (F : ∀ N,X N→Fields) {a b : Cost X}
    (mainBad : Rate 0 a) (wideBad : Rate 0 b)
    (book : ∀ᶠ N : ℕ in atTop,∀ x,64 ≤ N.size ∧
      Nonempty (AcceptedBook N (F N x).main) ∧ Nonempty (AcceptedBook N (F N x).wide) ∧
      (F N x).main.bad.natAbs.size ≤ a N x ∧ (F N x).wide.bad.natAbs.size ≤ b N x) :
    Rate 0 (fun N x=>terminalExtras (F N x)) := by
  have bs := Rate.bits (X:=X)
  have one := Rate.c (X:=X) 1
  have localProbes := (Rate.c (X:=X) 2).left ((bs.pow 8).add one)
  have degrees := (bs.add one).left (mainBad.add wideBad)
  apply (localProbes.add degrees).mono
  filter_upwards [book] with N reached
  intro x
  obtain ⟨large,⟨left⟩,⟨right⟩,l,r⟩ := reached x
  exact terminal_budget (F N x) _ _ left right large l r

end CofinalOddFieldExtrasRateCm

#print axioms CofinalOddFieldExtrasRateCm.probe_bound
#print axioms CofinalOddFieldExtrasRateCm.terminal_rate
