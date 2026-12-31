/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveFieldCm
public import MainMarkedRareAddressCm
public import MainMarkedRootedAverageCm

@[expose] public section

/-! Integrate both octave costs over the actual root marks of the
original field and vector law. -/
noncomputable section
namespace MainMarkedOctaveDebitCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthChildRationalGrid
open FifthOwnRationalPopulation (rationalCutoff workScale mesh)
open FifthWindowCase (topBits)
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits)
open Wave3GPrivateTenMainInputs (fieldHeight width degree law)
open MainRetimedCutRecurrenceCm (base stop)
open MainRetimedMarkedReserveCm (step)
open MainMarkedOctaveNormalizationCm (weight population)
open MainMarkedOctaveFieldCm (scale levelCap)
open FifthIncomingPublic (BaseFamily)
open OriginalSignedRootTape (finiteMean finiteMass)
open PhysicalFiniteSampler (decode)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 7700000

variable {N n q : ℕ} [Fact q.Prime]

def badAddr (N e : ℕ) (B : ℚ) (q Q r : ℕ) (s : ZMod q) : Prop :=
  MainMarkedRationalSecondMomentCm.bad q (rationalCutoff N) (fieldHeight N) (width N B e) (mesh N) Q r s

def load (B : ℚ) (N e e' P : ℕ) {n q : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : ℝ :=
  MainMarkedOctaveLoadCm.load (rationalCutoff N) (fieldHeight N) (width N B e) (2^e') P Q r (f Q r) s xs
    (weight N e e' B)

def typical (B : ℚ) (N e e' P : ℕ) {n q : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :=
  if badAddr N e B q Q r s then 0 else load B N e e' P f Q r s xs

def rare (B : ℚ) (N e e' P : ℕ) {n q : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :=
  if badAddr N e B q Q r s then load B N e e' P f Q r s xs else 0

theorem cases (B : ℚ) (N e e' P : ℕ) {n q : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :
    load B N e e' P f Q r s xs = typical B N e e' P f Q r s xs+rare B N e e' P f Q r s xs := by
  by_cases h : badAddr N e B q Q r s <;> simp [typical,rare,h]

theorem rare_nonneg (B : ℚ) (N e e' P : ℕ) {n q : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :
    0 ≤ rare B N e e' P f Q r s xs := by
  unfold rare
  split
  · exact MainMarkedOctaveLoadCm.nonnegative _ _ _ _ _ _ _ _ _ _ (weight N e e' B)
      (fun p _=>by
        unfold weight population childReference MainMarkedOctaveNormalizationCm.ordinary FixedContentBand.dens
          PhysicalSmoothProjection.density SmoothRatios.Ψ
        positivity)
  · exact le_rfl

private theorem loaded_of_decode (B : ℚ) (N e e' P : ℕ) {n q : ℕ}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :
    load B N e e' P f Q r s (VectorCoefficientLaw.listed (decode (n+2) xs))=load B N e e' P f Q r s xs := by
  unfold load MainMarkedOctaveLoadCm.load
  simp only [MainParentChildIncidences.tapeForm,PhysicalFiniteSampler.inverse]

private theorem finiteZero {j σ d : ℕ} (T : Set (Fin d→ℤ)) :
    finiteMean j σ T (fun _=>0)=0 := by
  have mask : T.indicator (fun _=>(0:ℝ))=(fun _=>0) := by
    funext x
    by_cases h : x∈T <;> simp [Set.indicator,h]
  change FifthOwnFieldCount.finiteMean σ j d (T.indicator (fun _=>0))/finiteMass j σ T=0
  rw [mask,FifthOwnFieldCount.meanZero,zero_div]

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : (9508/10000:ℝ) ≤ B) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} [Fact q.Prime],∀ (e P : ℕ) (fast : Bool),
      let e' := step N B e fast
      let Y := E e'
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → base N B ≤ e → stop N < e → e ≤ topBits N → e ≤ levelBits N 1 →
      4 ≤ q → LatePrivateCutoffs.units B N < q → q ≤ 2^e' → q ≤ 2^e → q ≤ 2^levelBits N 1 →
      (968/1000:ℝ)*H N ≤ Y → Y ≤ workScale N → Y ≤ log (V:ℝ) → E e ≤ workScale N →
      2^e' ≤ P → 2*P ≤ 2^e → V ≤ 3*M/4 → (∀ p : ℕ,p.Prime → p ≤ y → ¬p∣N) →
      ∀ {b : Polynomial (ZMod 2)}, Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (big : 64 ≤ N.size) (env : 0 < envSize M),
      let f := fun Q r=>family.form Q r
      let mean := fun g : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ =>
        PhysicalRootedLaw.count (law N B big env) (PhysicalRootedLaw.mark (q:=q) f)
          (fun z=>g z.1.1.1 z.1.1.2 z.2 z.1.2)
      let η := (D N)^(-7*IntegerInputScales.B N)
      mean (fun Q r s xs=>(max (typical B N e e' P f Q r s xs-levelCap N q) 0)^2) ≤ 39*η*(scale N q)^2 ∧
      mean (rare B N e e' P f) ≤ 102*(D N)^(300010:ℝ)*sqrt η*scale N q := by
  filter_upwards [MainMarkedOctaveFieldCm.field rh grh blo,MainMarkedRootedAverageCm.lift,
    MainMarkedRationalSecondMomentCm.reached rh grh blo,MainMarkedReferenceGrowthCm.rational rh blo,
    geometry,IntegerInputScales.schedule 2] with N field lift rational growth geo sched
  intro n q prime e P fast e' Y M V y deg elo later top early q4 above qY qcap qearly
    Ylow Yhigh YV ehi lo hi wfit rough b irr mon bd family big env f mean η
  let m := population N e B q
  let K := (D N)^(300010:ℝ)
  let F := fun (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ)=>
    (max (typical B N e e' P f Q r s (VectorCoefficientLaw.listed x)-levelCap N q) 0)^2
  let G := fun (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ)=>rare B N e e' P f Q r s (VectorCoefficientLaw.listed x)
  let R := fun Q r s=>((childBox q y M V Q r s).card:ℝ)
  have q2 : 2 < q := (by decide : 2 < 4).trans_le q4
  have qtop := qcap.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) top)
  have η0 : 0 < η := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have η1 : η ≤ 1 := rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [sched.2.2.2.2.1])
  have K1 : 1 ≤ K := one_le_rpow geo.1 (by norm_num)
  have K0 : 0 ≤ K := zero_le_one.trans K1
  have m0 : 0 < m := (exp_pos _).trans_le (growth e q elo top prime.out above qcap)
  have factor0 : 0 ≤ AuxiliaryOuterBand.factor 1 := (exp_pos _).le.trans (le_max_left _ _)
  have scale0 : 0 ≤ scale N q := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) factor0) (rpow_nonneg (zero_le_one.trans geo.1) _)) (Nat.cast_nonneg _)
  have cap0 : 0 ≤ levelCap N q := by unfold levelCap; positivity
  let A := 13*η*(scale N q)^2
  have A0 : 0 ≤ A := by unfold A; positivity
  have good := lift B deg q2 qtop f big env F (fun _ _ _=>A) (fun Q hQ r hr s adm => by
    refine ⟨A0,?_⟩
    by_cases bad : badAddr N e B q Q r s
    · have zero : F Q r s=(fun _=>0) := by funext x; simp only [F,typical,bad,ite_true,zero_sub,max_eq_right (neg_nonpos.mpr cap0),zero_pow (by decide : 2≠0)]
      rw [zero]
      rw [finiteZero]
      exact A0
    · exact (by
        simpa only [F,typical,bad,ite_false,load] using
          (field e P fast deg elo later top early q4 above qY qcap Ylow Yhigh YV ehi lo hi wfit rough hQ hr s adm
            irr mon bd family big).2 bad))
  have d := rational e q elo top q4 above qearly qcap
  have rareBound := MainMarkedRareAddressCm.masked q M R (badAddr N e B q) m0 η0 η1 K1 d.2 d.1
  have rarePaid := lift B deg q2 qtop f big env G
    (fun Q r s=>scale N q*(if badAddr N e B q Q r s then 1+K*(R Q r s/m) else 0))
    (fun Q hQ r hr s adm => by
      by_cases bad : badAddr N e B q Q r s
      · rw [ite_eq_left bad]
        refine ⟨mul_nonneg scale0 (add_nonneg zero_le_one (mul_nonneg K0 (div_nonneg (Nat.cast_nonneg _) m0.le))),?_⟩
        rw [mul_comm]
        simpa only [G,rare,bad,ite_true,load,mul_div_assoc] using
          (field e P fast deg elo later top early q4 above qY qcap Ylow Yhigh YV ehi lo hi wfit rough hQ hr s adm
            irr mon bd family big).1
      · rw [ite_eq_right bad,mul_zero]
        have zero : G Q r s=(fun _=>0) := by funext x; simp only [G,rare,bad,ite_false]
        rw [zero]
        rw [finiteZero]
        exact ⟨le_rfl,le_rfl⟩)
  simp only [F,typical,loaded_of_decode] at good
  simp only [G,rare,loaded_of_decode] at rarePaid
  rw [markedScale] at rarePaid
  refine ⟨good.trans ?_,rarePaid.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left (markedConst q M env A0) (by norm_num)).trans_eq (by unfold A; ring)
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rareBound scale0) (by norm_num)).trans_eq (by dsimp only [K]; ring)

end MainMarkedOctaveDebitCm

#print axioms MainMarkedOctaveDebitCm.reached
