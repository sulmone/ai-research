/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOwnMassCm
public import Wave3GMainRetimedMarkMass
public import Batteries.Tactic.OpenPrivate
import all Wave3GMainRetimedScalarTape

@[expose] public section

/-! Transfer a bound under the same realized affine root to the
original physical Main law, with its retained mark and exact vector. -/
noncomputable section
namespace MainMarkedRootedAverageCm

open Filter Finset Real FifthIncoming FifthChildRationalGrid FifthWindowCase
open Wave3GPrivateTenMainInputs (law sigma sigma_pos degree fieldHeight)
open OriginalSignedRootTape (finiteMass finiteMean)
open PhysicalFiniteSampler (decode)
open private tape dimension from Wave3GMainRetimedScalarTape
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 6200000

theorem lift :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} [Fact q.Prime] (B : ℚ),
      n+2=degree N → 2<q → q≤2^topBits N →
      ∀ (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (big : 64≤N.size) (env : 0<envSize (fieldHeight N)),
      ∀ (F : ℕ→ℕ→ZMod q→(Fin (n+2)→ℤ)→ℝ) (G : ℕ→ℕ→ZMod q→ℝ),
      (∀ Q∈fieldPrimes (fieldHeight N),∀ r∈offsets (fieldHeight N),∀ (s : ZMod q),admissible q Q r s →
        0≤G Q r s ∧ finiteMean N.size (sigma N B) (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s) (F Q r s)≤G Q r s) →
      PhysicalRootedLaw.count (law N B big env) (PhysicalRootedLaw.mark (q:=q) f)
        (fun z=>F z.1.1.1 z.1.1.2 z.2 (decode (n+2) z.1.2))≤
      3*markedMean q (fieldHeight N) G := by
  filter_upwards [dimension] with N dim
  intro n q prime B deg q2 qtop f big env F G bound
  let M := fieldHeight N
  let E := fun (Q r : ℕ) (s : ZMod q) => FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  have contact (Q : ℕ) (r : ℕ) (s : ZMod q) (adm : admissible q Q r s) :
      0<finiteMass N.size (sigma N B) (E Q r s) := by
    have p := (tape (B:=B) dim.2 (deg.trans_le dim.1) qtop q2 (f Q r) s adm (fun _=>0) (by simp)).1
    exact (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr prime.out.pos))).trans_le p
  rw [Wave3GMainRetimedMarkedMoment.marked_moment big env deg.symm f F,
      ←OriginalMainLocalCount.sameTape E F (fun Q _ r _ s adm=>contact Q r s adm)]
  have cmp := markedMono q M
    (fun Q r s=>(q:ℝ)*finiteMass N.size (sigma N B) (E Q r s)*finiteMean N.size (sigma N B) (E Q r s) (F Q r s))
    (fun Q r s=>3*G Q r s) (fun Q hQ r hr s adm => by
      have w := Wave3GMainRetimedMarkRoot.per_mark (B:=B) dim.2 (deg.trans_le dim.1) qtop q2 (f Q r) s adm
      have b := bound Q hQ r hr s adm
      have q0 : 0≤(q:ℝ) := Nat.cast_nonneg _
      exact (mul_le_mul_of_nonneg_left b.2 (mul_nonneg q0 (contact Q r s adm).le)).trans
        (mul_le_mul_of_nonneg_right w b.1))
  rw [markedScale] at cmp
  exact cmp

end MainMarkedRootedAverageCm

#print axioms MainMarkedRootedAverageCm.lift
