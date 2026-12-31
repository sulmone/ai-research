/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveDebitCm
public import MainMarkedOctaveSummationCm
public import Wave3GMainRetimedMarkMass

@[expose] public section

/-! The measured total incoming load of the complete parent octaves
is charged to the exact retained child mark and its bad mask. -/
noncomputable section
namespace MainMarkedOctaveAggregateCm

open Filter Finset Real IntegerInputScales FifthIncoming
open FifthOwnRationalPopulation (rationalCutoff workScale)
open FifthWindowCase (topBits)
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits)
open Wave3GPrivateTenMainInputs (fieldHeight width degree law)
open MainRetimedCutRecurrenceCm (base stop)
open MainRetimedMarkedReserveCm (step)
open MainMarkedOctaveDebitCm (load typical rare)
open MainMarkedOctaveFieldCm (scale levelCap)
open FifthIncomingPublic (BaseFamily)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 8300000

theorem charge (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : (9508/10000:ℝ)≤B) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} [Fact q.Prime],∀ (e : ℕ) (fast : Bool),
      let e' := step N B e fast
      let Y := E e'
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → base N B≤e → stop N < e → e≤topBits N → e≤levelBits N 1 →
      4≤q → LatePrivateCutoffs.units B N < q → q≤2^e' → q≤2^e → q≤2^levelBits N 1 →
      (968/1000:ℝ)*H N≤Y → Y≤workScale N → Y≤log (V:ℝ) → E e≤workScale N →
      V≤3*M/4 → (∀ p : ℕ,p.Prime → p≤y → ¬p∣N) →
      ∀ {b : Polynomial (ZMod 2)}, Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (big : 64≤N.size) (env : 0 < envSize M),
      ∀ (J : Finset ℕ), J⊆Ico e' e →
      ∀ bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop,
      let f := fun Q r=>family.form Q r
      let mean := fun g : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ =>
        PhysicalRootedLaw.count (law N B big env) (PhysicalRootedLaw.mark (q:=q) f)
          (fun z=>g z.1.1.1 z.1.1.2 z.2 z.1.2)
      let η := (D N)^(-7*IntegerInputScales.B N)
      mean (fun Q r s xs=>if bad Q r s xs then ∑k∈J,load B N e e' (2^k) f Q r s xs else 0)≤
        (J.card:ℝ)*levelCap N q*mean (fun Q r s xs=>if bad Q r s xs then 1 else 0)+
          2*((J.card:ℝ)+1)*sqrt (39*η)*scale N q+
          (J.card:ℝ)*(102*(D N)^(300010:ℝ)*sqrt η*scale N q) := by
  filter_upwards [MainMarkedOctaveDebitCm.reached rh grh blo,Wave3GMainRetimedMarkMass.mark_mass,geometry]
    with N band mass geo
  intro n q prime e fast e' Y M V y deg elo later top initial q4 above qY qcap qearly Ylow Yhigh YV ehi
    wfit rough b irr mon bd family big env J within bad f mean η
  let P := law N B big env
  let mark := PhysicalRootedLaw.mark (q:=q) f
  let I := fun (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ))=>∑k∈J,load B N e e' (2^k) f Q r s xs
  let T := fun (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ))=>∑k∈J,typical B N e e' (2^k) f Q r s xs
  let R := fun (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ))=>∑k∈J,rare B N e e' (2^k) f Q r s xs
  let cap := (J.card:ℝ)*levelCap N q
  let err := ((J.card:ℝ)+1)*sqrt (39*η)*scale N q
  let errAddr := (J.card:ℝ)*(102*(D N)^(300010:ℝ)*sqrt η*scale N q)
  have q2 : 2 < q := (by decide : 2 < 4).trans_le q4
  have qtop := qcap.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) top)
  have massFull : mean (fun _ _ _ _=>1)≤3 := mass B big env n q deg q2 qtop f
  have principal (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : I Q r s xs≤T Q r s xs+R Q r s xs := by
    unfold I T R
    rw [←sum_add_distrib]
    exact sum_le_sum (fun k _=>(MainMarkedOctaveDebitCm.cases B N e e' (2^k) f Q r s xs).le)
  have rare0 (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : 0≤R Q r s xs :=
    sum_nonneg (fun k _=>MainMarkedOctaveDebitCm.rare_nonneg B N e e' (2^k) f Q r s xs)
  have bounds (k : ℕ) (hk : k∈J) :=
    have range := mem_Ico.mp (within hk)
    have lo := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) range.1
    have hi : 2*2^k≤2^e := by
      rw [mul_comm (2:ℕ),←pow_succ]
      exact Nat.pow_le_pow_right (by decide) range.2
    band e (2^k) fast deg elo later top initial q4 above qY qcap qearly Ylow Yhigh YV ehi lo hi wfit rough irr mon bd family big env
  have ηp : 0<η := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have factor0 : 0 < AuxiliaryOuterBand.factor 1 := (exp_pos _).trans_le (le_max_left _ _)
  have scale0 : 0 < scale N q := div_pos
    (mul_pos (mul_pos (by norm_num) factor0) (rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _))
    (Nat.cast_pos.mpr prime.out.pos)
  have root := sqrt_pos.mpr (show 0 < 39*η by positivity)
  have errp : 0 < err := by unfold err; positivity
  have excess := MainMarkedOctaveSummationCm.excess P mark J
    (fun k z=>typical B N e e' (2^k) f z.1.1.1 z.1.1.2 z.2 z.1.2)
    (levelCap N q) (39*η*(scale N q)^2) (fun k hk=>(bounds k hk).1)
  have excessPaid : mean (fun Q r s xs=>(max (T Q r s xs-cap) 0)^2)≤err^2 := by
    apply excess.trans
    have enlarge : (J.card:ℝ)*sqrt (39*η)*scale N q≤err := by
      unfold err
      gcongr
      linarith only [Nat.cast_nonneg (α:=ℝ) J.card]
    exact (by
      calc
        _ = ((J.card:ℝ)*sqrt (39*η)*scale N q)^2 := by
          rw [mul_pow,mul_pow,sq_sqrt (by positivity : 0≤39*η)]
          ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) enlarge 2)
  have rarePaid : mean R≤errAddr := by
    change PhysicalRootedLaw.count P mark _≤errAddr
    rw [show (fun z : PhysicalRootedLaw.Tape×ZMod q=>R z.1.1.1 z.1.1.2 z.2 z.1.2) =
        (fun z=>∑k∈J,rare B N e e' (2^k) f z.1.1.1 z.1.1.2 z.2 z.1.2) from rfl,
      MainMarkedOctaveSummationCm.sum]
    exact (sum_le_sum (fun k hk=>(bounds k hk).2)).trans_eq (by unfold errAddr; rw [sum_const,nsmul_eq_mul])
  have charged := MainMarkedWeightedChildChargeCm.charged (B:=B) big env deg.symm f I T R bad cap err errAddr
    errp massFull principal rare0 excessPaid rarePaid
  exact charged.trans_eq (by unfold err; ring)

end MainMarkedOctaveAggregateCm

#print axioms MainMarkedOctaveAggregateCm.charge
