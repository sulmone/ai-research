/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCentralTape
public import Wave3GPhysicalFibreTape
public import Wave3GAnchorRetention

@[expose] public section

noncomputable section
namespace Wave3GCentralFibreGuard

open Real Filter Finset FiniteExpectation OriginalFieldLaw IntegerInputScales StrongConcentration
open AuxiliaryPrintedScales CoefficientFibres
open Wave3GPhysicalFibreTape (decode reaches)
open Wave3GAnchorRetention
open scoped Classical Topology
set_option maxHeartbeats 1300000
set_option maxRecDepth 13000

def complete (d : ℕ) (xs : List (Option ℤ)) : Prop :=
  xs=VectorCoefficientLaw.listed (decode d xs)

def central (N d : ℕ) (xs : List (Option ℤ)) : Prop :=
  ‖coefficientVector (decode d xs)‖≤(noise N:ℝ)*(N.size:ℝ)^2

theorem indicator (N d : ℕ) :
    (fun xs : List (Option ℤ) => if complete d xs ∧ ¬central N d xs then (1:ℝ) else 0)=
    DyadicSearchLaw.completed (Wave3GCentralTape.bad (d:=d) N.size (noise N)) := by
  funext xs
  by_cases h : complete d xs
  · have e : xs=VectorCoefficientLaw.listed (decode d xs) := h
    unfold DyadicSearchLaw.completed
    rw [ite_eq_left e]
    simp only [h,true_and,Wave3GCentralTape.bad,central,not_le]
  · have e : xs≠VectorCoefficientLaw.listed (decode d xs) := h
    unfold DyadicSearchLaw.completed
    rw [ite_eq_right e,ite_eq_right (fun t => h t.1)]

theorem probability_on_tape (N n : ℕ) (jp : 0<N.size) :
    (SharedRootDrawCm.coefficientLaw N n jp).prob
      (fun xs => complete (n+2) xs ∧ ¬central N (n+2) xs)=
    DyadicCoefficientDraw.tape (noise N) N.size (n+2)
      (DyadicSearchLaw.completed (Wave3GCentralTape.bad (d:=n+2) N.size (noise N))) := by
  let f : List (Option ℤ)→ℝ :=
    fun xs => if complete (n+2) xs ∧ ¬central N (n+2) xs then 1 else 0
  let g : List (Option ℤ)→ℝ :=
    DyadicSearchLaw.completed (Wave3GCentralTape.bad (d:=n+2) N.size (noise N))
  have hfg : f=g := indicator N (n+2)
  have hmean :
      (OriginalFiniteCoefficientLaw.vectors (noise N) N.size (SharedRootDrawCm.noise_pos N) jp (n+2)).mean f=
      DyadicCoefficientDraw.tape (noise N) N.size (n+2) f :=
    OriginalFiniteCoefficientLaw.original (noise N) N.size (SharedRootDrawCm.noise_pos N) jp (n+2) f
  let p := SharedRootDrawCm.coefficientLaw N n jp
  have d : p.prob (fun xs => complete (n+2) xs ∧ ¬central N (n+2) xs)=p.mean f := by
    unfold Law.prob
    apply p.congr
    intro xs _
    dsimp only [f]
    by_cases hh : complete (n+2) xs ∧ ¬central N (n+2) xs
    · simp only [ite_eq_left hh]
    · simp only [ite_eq_right hh]
  have v : p=OriginalFiniteCoefficientLaw.vectors (noise N) N.size (SharedRootDrawCm.noise_pos N) jp (n+2) := rfl
  have z := congrArg (fun t : Law SharedRootDrawCm.Coefficients => t.mean f) v
  exact d.trans (z.trans (hmean.trans (congrArg (DyadicCoefficientDraw.tape (noise N) N.size (n+2)) hfg)))

theorem probability : ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (jp : 0<N.size),n+2≤N.size →
    (SharedRootDrawCm.coefficientLaw N n jp).prob
      (fun xs => complete (n+2) xs ∧ ¬central N (n+2) xs)≤exp (-(100*H N)) := by
  filter_upwards [Wave3GCentralTape.finite] with N finite
  intro n jp dim
  exact (probability_on_tape N n jp).trans_le
    (finite (d:=n+2) (σ:=noise N) (SharedRootDrawCm.noise_pos N) dim)

/-- Discard a source value with no central representative at the cost
of the coefficient norm exception, once for each candidate site. -/
theorem lost : ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (jp : 0<N.size),n+2≤N.size →
    ∀{I A : Type} (P : Finset I) (observe : I→List (Option ℤ)→A) (source : I→A→Prop),
    let p := SharedRootDrawCm.coefficientLaw N n jp
    let known (i : I) (z : A) := ∃xs∈p.support,observe i xs=z ∧ central N (n+2) xs
    let Z := total P (rawBit observe source)
    let Zc := total P (rawBit observe (fun i z => source i z ∧ known i z))
    (∀i∈P,∀xs∈p.support,source i (observe i xs) → complete (n+2) xs) →
    p.mean (fun xs => Z xs-Zc xs)≤(P.card:ℝ)*exp (-(100*H N)) := by
  filter_upwards [probability] with N prob
  intro n jp fit I A P observe source p known Z Zc full
  have cost i (hi : i∈P) :
      p.mean (fun xs => rawBit observe source i xs-
        rawBit observe (fun i z => source i z ∧ known i z) i xs)≤exp (-(100*H N)) := by
    apply le_trans _ (prob n jp fit)
    apply p.mono
    intro xs hx
    by_cases h : source i (observe i xs)
    · have hC := full i hi xs hx h
      by_cases hc : central N (n+2) xs
      · have yes : known i (observe i xs) := ⟨xs,hx,rfl,hc⟩
        simp [rawBit,h,hc,yes]
      · by_cases known' : known i (observe i xs) <;> simp [rawBit,h,hC,hc,known']
    · simp only [rawBit,h,false_and,ite_false,sub_self];split <;> norm_num
  have split : (fun xs => Z xs-Zc xs) = fun xs => ∑i∈P,(rawBit observe source i xs-
      rawBit observe (fun i z => source i z ∧ known i z) i xs) := by
    funext xs
    simp only [Z,Zc,total,sum_sub_distrib]
  rw [split,p.mean_sum]
  have upper := sum_le_sum (s:=P) (fun i hi => cost i hi)
  simpa only [sum_const,nsmul_eq_mul] using upper

end Wave3GCentralFibreGuard

#print axioms Wave3GCentralFibreGuard.probability
#print axioms Wave3GCentralFibreGuard.lost
