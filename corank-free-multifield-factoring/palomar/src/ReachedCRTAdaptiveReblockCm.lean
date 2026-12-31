/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedPublicBlockReaderCm
public import ReachedPrivatePlanMean
public import ReachedNarrowCRTPhysicalCm
import all ReachedPrivatePlanMean

@[expose] public section

/-! Reblock the finite adaptive experiment into private draws and the
common public reader. Charge the checked CRT switch at each admitted
public leaf, including branches which factor before that leaf. -/
noncomputable section
namespace ReachedCRTAdaptiveReblockCm

open FairStoppedSuffix FairStoppedSuffix.Reader
open ReachedProductMeanDraft (avg avg_equiv)
open PrivateVirtualUniform (prob indicator)
open AdaptiveClassDraw (Plan ideal score)
open ReachedPrivatePlanAgreement (fixed)
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open KalaiCompositeAmbient (endpointClasses)
open scoped Classical BigOperators

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 130000

private theorem mean_mono {A : Type*} (r : Reader A) {f g : A→ℝ} (order : ∀ a,f a≤g a) :
    r.mean f≤r.mean g := by
  induction r with
  | done a => exact order a
  | draw a b x y => exact div_le_div_of_nonneg_right (add_le_add x y) (by norm_num)

private theorem mean_avg {A U : Type*} [Fintype U] (r : Reader A) (pay : U→A→ℝ) :
    avg (fun u=>r.mean (pay u))=r.mean (fun a=>avg (fun u=>pay u a)) := by
  induction r with
  | done a => rfl
  | draw a b x y =>
    change avg (fun u=>(a.mean (pay u)+b.mean (pay u))/2) =
      (a.mean (fun v=>avg (fun u=>pay u v))+b.mean (fun v=>avg (fun u=>pay u v)))/2
    rw [←x,←y]
    unfold avg
    rw [←Finset.sum_div,Finset.sum_add_distrib]
    ring

private theorem half_mean {A : Type*} (r : Reader A) (pay : A→ℝ) :
    r.mean (fun a=>(1/2:ℝ)*pay a)=(1/2:ℝ)*r.mean pay := by
  simpa only [mul_comm (1/2:ℝ)] using Reader.mean_mul r pay (1/2:ℝ)

private theorem read_mean {A : Type*} (r : Reader A) (cap : ℕ) (fits : r.depth≤cap) (pay : A→ℝ) :
    uniform cap (fun bits=>match r.read bits with | none=>0 | some (x,_)=>pay x)=r.mean pay := by
  have exactMean := Reader.uniform_suffix r cap 0 fits (fun a _=>pay a)
  rw [Nat.add_zero] at exactMean
  exact exactMean

/-- On a common deterministic public reader, integrate the CRT bound
over public leaves rather than conditioning on a guessed fair prefix. -/
theorem public_half {A U : Type*} [Fintype U] (r : Reader A)
    (admitted : A→Prop) (wins : U→A→Prop)
    (leaf : ∀ a,admitted a → (1/2:ℝ)≤prob (fun u=>wins u a)) :
    (1/2:ℝ)*r.mean (fun a=>indicator (admitted a))≤
      avg (fun u=>r.mean (fun a=>indicator (admitted a ∧ wins u a))) := by
  rw [mean_avg,←half_mean]
  apply mean_mono
  intro a
  by_cases h : admitted a
  · have cost := leaf a h
    change (1/2:ℝ)≤avg (fun u => indicator (wins u a)) at cost
    simpa only [h,true_and,indicator,ite_true,mul_one] using cost
  · simp [h,indicator,avg]

/-- Couple a bounded realized reader to exact public leaves on one
uniform word. The realized reader may stop at an earlier factor. -/
theorem realized_mean {A : Type*} (visible : Reader A) (real : Reader Bool) (cap : ℕ)
    (publicFits : visible.depth≤cap) (realFits : real.depth≤cap) (win : A→Prop)
    (matched : ∀ bits : List Bool,bits.length=cap →
      ∀ a tail, visible.read bits=some (a,tail) → win a →
        ∃ unused,real.read bits=some (true,unused)) :
    visible.mean (fun a=>indicator (win a))≤real.mean score := by
  rw [←read_mean visible cap publicFits,←read_mean real cap realFits]
  apply FairCursorLaw.uniform_mono
  intro bits fits
  cases h : visible.read bits with
  | none =>
    cases actual : real.read bits with
    | none => norm_num
    | some pair =>
      obtain ⟨b,_⟩ := pair
      cases b <;> norm_num [score]
  | some entry =>
    obtain ⟨a,tail⟩ := entry
    by_cases good : win a
    · obtain ⟨unused,hit⟩ := matched bits fits a tail h good
      rw [hit]
      simp [indicator,score,good]
    · cases actual : real.read bits with
      | none => norm_num [indicator,good]
      | some pair =>
        obtain ⟨b,_⟩ := pair
        cases b <;> norm_num [indicator,good,score]

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)]

abbrev Draws (u v raw : ℕ) [Fact (2<u)] [Fact (2<v)] := Fin raw→Classes u v

private theorem projection (start : Classes u v) (ends : Draws u v raw)
    (t : Wave3GCRTEndpointCertificate.Fibre start ends) :
    endpointClasses start (fun i=>(t i).val)=ends := by
  funext i
  have h := (t i).property
  change (canonical start).classOf*(t i).val^2=(canonical (ends i)).classOf at h
  simpa only [endpointClasses,canonical_represents] using h

theorem endpoint_average {A : Type*} (start : Classes u v)
    (visible : Draws u v raw→Reader A) (admitted : Draws u v raw→A→Prop)
    (wins : Draws u v raw→A→Prop)
    (leaf : ∀ ends : Draws u v raw,
      ∀ [Fintype (Wave3GCRTEndpointCertificate.Fibre start ends)]
        [Nonempty (Wave3GCRTEndpointCertificate.Fibre start ends)],
      ∀ a,admitted ends a → (1/2:ℝ)≤prob (fun t : Wave3GCRTEndpointCertificate.Fibre start ends=>
        wins (fun i=>(t i).val) a)) :
    (1/2:ℝ)*avg (fun t=>(visible (endpointClasses start t)).mean
      (fun a=>indicator (admitted (endpointClasses start t) a))) ≤
    avg (fun t=>(visible (endpointClasses start t)).mean
      (fun a=>indicator (admitted (endpointClasses start t) a ∧ wins t a))) := by
  let lo (t : Draws u v raw) := (1/2:ℝ)*(visible (endpointClasses start t)).mean
    (fun a=>indicator (admitted (endpointClasses start t) a))
  let hi (t : Draws u v raw) := (visible (endpointClasses start t)).mean
    (fun a=>indicator (admitted (endpointClasses start t) a ∧ wins t a))
  have bound := ReachedClassFibreMean.original start lo hi (by
    intro ends finite live
    simp only [lo,hi,projection start ends]
    rw [ReachedProductMeanDraft.avg_const]
    exact public_half (visible ends) (admitted ends)
      (fun (t : Wave3GCRTEndpointCertificate.Fibre start ends) a=>wins (fun i=>(t i).val) a)
      (@leaf ends finite live))
  change avg lo≤avg hi at bound
  unfold avg lo at bound
  rwa [←Finset.mul_sum,mul_div_assoc] at bound

/-- Pass from the separated public experiment to the original mixed
private/public ideal plan. Exact realized leaves can include earlier
safe factors and need not read all the public bits. -/
theorem plan_half {A : Type*} {E : Type} [Fintype E] [Nonempty E] (start : Classes u v)
    (coordinate : Classes u v ≃ E) (plan : Plan E raw)
    (visible : Draws u v raw→Reader A) (admitted : Draws u v raw→A→Prop)
    (wins : Draws u v raw→A→Prop)
    (cap : Draws u v raw→ℕ)
    (fits : ∀ t,(visible (endpointClasses start t)).depth≤cap t ∧
      (fixed plan (coordinate ∘ t)).depth≤cap t)
    (reached : ∀ t bits,bits.length=cap t →
      ∀ a tail,(visible (endpointClasses start t)).read bits=some (a,tail) →
        admitted (endpointClasses start t) a ∧ wins t a →
          ∃ rest,(fixed plan (coordinate ∘ t)).read bits=some (true,rest))
    (leaf : ∀ ends : Draws u v raw,
      ∀ [Fintype (Wave3GCRTEndpointCertificate.Fibre start ends)]
        [Nonempty (Wave3GCRTEndpointCertificate.Fibre start ends)],
      ∀ a,admitted ends a → (1/2:ℝ)≤prob (fun t : Wave3GCRTEndpointCertificate.Fibre start ends=>
        wins (fun i=>(t i).val) a)) :
    (1/2:ℝ)*avg (fun t=>(visible (endpointClasses start t)).mean
      (fun a=>indicator (admitted (endpointClasses start t) a))) ≤ ideal plan := by
  apply (endpoint_average start visible admitted wins leaf).trans
  have each (t : Draws u v raw) :
      (visible (endpointClasses start t)).mean (fun a=>indicator (admitted (endpointClasses start t) a ∧ wins t a))≤
        (fixed plan (coordinate ∘ t)).mean score :=
    realized_mean _ _ (cap t) (fits t).1 (fits t).2 _ (reached t)
  have upper : avg (fun t=>(visible (endpointClasses start t)).mean
      (fun a=>indicator (admitted (endpointClasses start t) a ∧ wins t a)))≤
        avg (fun t : Draws u v raw=>(fixed plan (coordinate ∘ t)).mean score) := by
    unfold avg
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _=>each t)) (Nat.cast_nonneg _)
  refine upper.trans_eq ?_
  let e : (Fin raw→Classes u v) ≃ (Fin raw→E) := Equiv.piCongrRight (fun _=>coordinate)
  have changeOfVariables := avg_equiv e (fun t=>(fixed plan t).mean score)
  exact changeOfVariables.trans (ReachedPrivatePlanMean.fixed_mean plan)

end ReachedCRTAdaptiveReblockCm

#print axioms ReachedCRTAdaptiveReblockCm.public_half
#print axioms ReachedCRTAdaptiveReblockCm.realized_mean
#print axioms ReachedCRTAdaptiveReblockCm.endpoint_average
#print axioms ReachedCRTAdaptiveReblockCm.plan_half
