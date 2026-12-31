/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedCRTAdaptiveReblockCm
public import Wave3GConstantBatch

@[expose] public section

/-! Bound the winning plan on a single ideal class array and public word.
All five debits live in this product experiment. Only the successful
Boolean projection has to be executed by the physical batch. -/
noncomputable section
namespace CofinalIdealWinningFloorCm

open BitTape FairStoppedSuffix FairStoppedSuffix.Reader
open ReachedProductMeanDraft (avg avg_equiv)
open PrivateVirtualUniform (indicator prob prob_mono prob_prod prob_or prob_union)
open AdaptiveClassDraw (Plan ideal score)
open ReachedPrivatePlanAgreement (fixed)
open ReachedCRTAdaptiveReblockCm (Draws endpoint_average)
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open KalaiCompositeAmbient (endpointClasses)
open ReachedNarrowCRTFibreCm (wins)
open BatchStageTraceCm (Phase)
open scoped Classical BigOperators

set_option maxRecDepth 38000
set_option maxHeartbeats 7900000
set_option synthInstance.maxSize 150000

abbrev Word (fuel : ℕ) := Fin fuel→Bool
abbrev Experiment (E : Type) (n fuel : ℕ) := (Fin n→E) × Word fuel
abbrev Seeded (E : Type) (n fuel : ℕ) := E × Experiment E n fuel

/-- A finite word has the usual fair stopped-reader mean, regardless of
how much suffix a successful leaf leaves unread. -/
def readEvent {A : Type*} (r : Reader A) (test : A→Prop) (bits : List Bool) : Prop :=
  ∃ a tail,r.read bits=some (a,tail) ∧ test a

private theorem word_avg (fuel : ℕ) (pay : List Bool→ℝ) :
    uniform fuel pay=avg (fun x : Word fuel=>pay (List.ofFn x)) := by
  rw [←BitZFair.sum_uniform,avg,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow]
  rw [one_div_pow]
  simp only [div_eq_mul_inv,one_mul]
  exact mul_comm _ _

theorem read_mass {A : Type*} (r : Reader A) (test : A→Prop) (fuel : ℕ) (fits : r.depth≤fuel) :
    prob (fun x : Word fuel=>readEvent r test (List.ofFn x))=r.mean (fun a=>indicator (test a)) := by
  change avg (fun x : Word fuel=>indicator (readEvent r test (List.ofFn x)))=_
  rw [←word_avg fuel (fun bits=>indicator (readEvent r test bits))]
  have exactRead := Reader.uniform_suffix r fuel 0 fits (fun a _=>indicator (test a))
  rw [Nat.add_zero] at exactRead
  have eq : (fun bits=>indicator (readEvent r test bits))=
      (fun bits=>match r.read bits with | none=>0 | some (a,_)=>indicator (test a)) := by
    funext bits
    cases h : r.read bits with
    | none => simp [readEvent,h,indicator]
    | some got =>
      rcases got with ⟨a,tail⟩
      simp [readEvent,h]
  rw [eq]
  exact exactRead

/-- A bounded public prefix leaves a fresh uniform word even when its
length depends on the frozen class array or on earlier public outcomes. -/
theorem suffix_mass {A : Type*} (r : Reader A) (test : A→List Bool→Prop)
    (cap fresh : ℕ) (fits : r.depth≤cap) :
    prob (fun word : Word (cap+fresh)=>∃ a tail,r.read (List.ofFn word)=some (a,tail) ∧
      test a (tail.take fresh))=r.mean (fun a=>prob (fun word : Word fresh=>test a (List.ofFn word))) := by
  change avg (fun word : Word (cap+fresh)=>indicator (∃ a tail,
    r.read (List.ofFn word)=some (a,tail) ∧ test a (tail.take fresh)))=_
  rw [←word_avg (cap+fresh) (fun bits=>indicator (∃ a tail,
    r.read bits=some (a,tail) ∧ test a (tail.take fresh)))]
  have pay : (fun bits=>indicator (∃ a tail,r.read bits=some (a,tail) ∧ test a (tail.take fresh)))=
      (fun bits=>match r.read bits with
        | none=>0 | some (a,tail)=>indicator (test a (tail.take fresh))) := by
    funext bits
    cases r.read bits with
    | none => simp [indicator]
    | some z => rcases z with ⟨_,_⟩; simp
  rw [pay]
  calc
    _ = r.mean (fun a=>uniform fresh (fun bits=>indicator (test a bits))) :=
      Reader.uniform_suffix r cap fresh fits (fun a bits=>indicator (test a bits))
    _ = _ := by
      apply congrArg r.mean
      funext a
      exact word_avg fresh (fun bits=>indicator (test a bits))

/-- When the field law uses a fresh word and no prefix-specific input,
the reached screen's varying cut does not change its joint law with the
class array. This translates the independent field-mask experiment to
chronological public words without adding draws. -/
theorem product_after_prefix {X A : Type*} [Fintype X] (r : X→Reader A)
    (cap fresh : ℕ) (fits : ∀ x,(r x).depth≤cap) (test : X→List Bool→Prop) :
    prob (fun x : X × Word (cap+fresh)=>∃ a tail,(r x.1).read (List.ofFn x.2)=some (a,tail) ∧
      test x.1 (tail.take fresh))=
      prob (fun x : X × Word fresh=>test x.1 (List.ofFn x.2)) := by
  rw [prob_prod (fun (x : X) (word : Word (cap+fresh))=>
    ∃ a tail,(r x).read (List.ofFn word)=some (a,tail) ∧ test x (tail.take fresh)),
    prob_prod (fun (x : X) (word : Word fresh)=>test x (List.ofFn word))]
  apply congrArg (fun total : ℝ=>total/(Fintype.card X:ℝ))
  refine Finset.sum_congr rfl (fun x _=>?_)
  rw [suffix_mass (r x) (fun _ bits=>test x bits) cap fresh (fits x),Reader.mean_const]

def planWins {E : Type} {n fuel : ℕ} (plan : Plan E n) (x : Experiment E n fuel) : Prop :=
  readEvent (fixed plan x.1) (fun b=>b=true) (List.ofFn x.2)

/-- Exact ideal wins, with class asks integrated out of the same finite
product used for every ideal failure estimate. -/
theorem ideal_product {E : Type} [Fintype E] [Nonempty E] {n : ℕ}
    (plan : Plan E n) (fuel : ℕ) (fits : ∀ t,(fixed plan t).depth≤fuel) :
    ideal plan=prob (planWins (fuel:=fuel) plan) := by
  rw [←ReachedPrivatePlanMean.fixed_mean]
  change avg (fun t : Fin n→E=>(fixed plan t).mean score)=
    prob (fun x : Experiment E n fuel=>readEvent (fixed plan x.1) (fun b=>b=true) (List.ofFn x.2))
  rw [prob_prod (fun (t : Fin n→E) (word : Word fuel)=>
    readEvent (fixed plan t) (fun b=>b=true) (List.ofFn word))]
  have scoreEq : score=(fun b=>indicator (b=true)) := by
    funext b
    cases b <;> simp [score,indicator]
  change avg (fun t : Fin n→E=>(fixed plan t).mean score)=
    avg (fun t : Fin n→E=>prob (fun x : Word fuel=>
      readEvent (fixed plan t) (fun b=>b=true) (List.ofFn x)))
  apply congrArg avg
  funext t
  rw [scoreEq]
  exact (read_mass (fixed plan t) (fun b=>b=true) fuel (fits t)).symm

def seedWins {C E : Type} {n fuel : ℕ} (coordinate : C≃E) (next : E→Plan E n)
    (x : Seeded C n fuel) : Prop :=
  readEvent (fixed (next (coordinate x.1)) (coordinate ∘ x.2.1)) (fun b=>b=true) (List.ofFn x.2.2)

/-- The first shared class is one ordinary ideal ask. Later asks can
interleave with public bits without changing this product law. -/
theorem ideal_seeded {C E : Type} [Fintype C] [Fintype E] [Nonempty E] {n : ℕ}
    (coordinate : C≃E) (next : E→Plan E n) (fuel : ℕ)
    (fits : ∀ c (t : Fin n→E),(fixed (next c) t).depth≤fuel) :
    ideal (.ask next)=prob (seedWins (fuel:=fuel) coordinate next) := by
  change avg (fun c : E=>ideal (next c))=prob (fun x : Seeded C n fuel=>
    readEvent (fixed (next (coordinate x.1)) (coordinate ∘ x.2.1)) (fun b=>b=true) (List.ofFn x.2.2))
  rw [←avg_equiv coordinate (fun c=>ideal (next c)),
    prob_prod (fun (c : C) (x : Experiment C n fuel)=>
      readEvent (fixed (next (coordinate c)) (coordinate ∘ x.1)) (fun b=>b=true) (List.ofFn x.2))]
  unfold avg
  congr 1
  refine Finset.sum_congr rfl (fun c _=>?_)
  let e : Experiment C n fuel≃Experiment E n fuel :=
    Equiv.prodCongr (Equiv.piCongrRight (fun _=>coordinate)) (Equiv.refl (Word fuel))
  exact (ideal_product (next (coordinate c)) fuel (fits _)).trans
    (PrivateVirtualUniform.prob_equiv e (planWins (fuel:=fuel) (next (coordinate c)))).symm

private theorem probability_split {X : Type*} [Fintype X] (a b : X→Prop) :
    prob a=prob (fun x=>a x ∧ b x)+prob (fun x=>a x ∧ ¬b x) := by
  unfold prob
  rw [←add_div,←Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun x _=>?_)
  by_cases ha : a x
  · by_cases hb : b x <;> simp [indicator,ha,hb]
  · simp [indicator,ha]

private theorem total_price : (∑ p : Phase,Wave3GConstantBatch.phasePrice p)=24/25 := by
  have names : (Finset.univ : Finset Phase)={.setup,.cascade,.auxiliary,.sparse,.reconstruction} := by decide
  rw [names]
  norm_num [Wave3GConstantBatch.phasePrice]

/-- Each failure charge is restricted to the same admitted product.
The coverage implication can include overlap and early proper factors. -/
theorem five_subtractions {X : Type*} [Fintype X] (admit good : X→Prop) (failed : Phase→X→Prop)
    (covered : ∀ x,admit x → ¬good x → ∃ p,failed p x)
    (prices : ∀ p,prob (fun x=>admit x ∧ failed p x)≤Wave3GConstantBatch.phasePrice p*prob admit) :
    (1/25:ℝ)*prob admit≤prob good := by
  have debt := (prob_mono (p:=fun x=>admit x ∧ ¬good x)
    (q:=fun x=>∃ p,admit x ∧ failed p x) (fun x hx=>by
      obtain ⟨p,seen⟩ := covered x hx.1 hx.2
      exact ⟨p,hx.1,seen⟩)).trans (prob_union (fun p x=>admit x ∧ failed p x))
  have price : (∑ p : Phase,prob (fun x=>admit x ∧ failed p x))≤(24/25:ℝ)*prob admit :=
    (Finset.sum_le_sum (fun p _=>prices p)).trans_eq (by rw [←Finset.sum_mul,total_price])
  have keep := prob_mono (p:=fun x=>admit x ∧ good x) (q:=good) (fun _ h=>h.2)
  linarith only [probability_split admit good,debt,price,keep]

private theorem mean_mono {A : Type*} (r : Reader A) {f g : A→ℝ} (le : ∀ a,f a≤g a) : r.mean f≤r.mean g := by
  induction r with
  | done a => exact le a
  | draw l r hl hr => exact div_le_div_of_nonneg_right (add_le_add hl hr) (by norm_num)

/-- Lift a stage quota at each reached public leaf. It integrates using
the unread fair suffix of that leaf, so histories may have different cuts. -/
theorem conditional_stage {A B : Type*} (before : Reader A) (next : A→Reader B)
    (admit : A→Prop) (miss : A→B→Prop) (price : ℝ)
    (perLeaf : ∀ a,admit a → (next a).mean (fun b=>indicator (miss a b))≤price) :
    (before.bind (fun a=>(next a).bind (fun b=>.done (admit a ∧ miss a b)))).mean indicator≤
      price*before.mean (fun a=>indicator (admit a)) := by
  rw [Reader.mean_bind]
  rw [mul_comm price,←Reader.mean_mul]
  apply mean_mono
  intro a
  rw [Reader.mean_bind]
  by_cases ha : admit a
  · simpa [ha,Reader.mean,indicator] using perLeaf a ha
  · simp [ha,Reader.mean,indicator,Reader.mean_const]

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]

/-- Every leaf predicate uses the same projected endpoint classes and
the same finite public word, including across the CRT fibre. -/
def leaf {A : Type*} {fuel : ℕ} (visible : Classes u v→Draws u v raw→Reader A)
    (pay : Classes u v→Draws u v raw→A→Prop) (x : Seeded (Classes u v) raw fuel) : Prop :=
  readEvent (visible x.1 (endpointClasses x.1 x.2.1)) (pay x.1 x.2.1) (List.ofFn x.2.2)

omit [NeZero (u*v)] in
private theorem leaf_mass {A : Type*} (fuel : ℕ) (visible : Classes u v→Draws u v raw→Reader A)
    (pay : Classes u v→Draws u v raw→A→Prop) (fits : ∀ start ends,(visible start ends).depth≤fuel) :
    prob (leaf (fuel:=fuel) visible pay)=
      avg (fun start=>avg (fun t=>(visible start (endpointClasses start t)).mean
        (fun a=>indicator (pay start t a)))) := by
  unfold leaf
  rw [prob_prod (fun (start : Classes u v) (x : Experiment (Classes u v) raw fuel)=>
    readEvent (visible start (endpointClasses start x.1)) (pay start x.1) (List.ofFn x.2))]
  change avg (fun start=>prob (fun x : Experiment (Classes u v) raw fuel=>
    readEvent (visible start (endpointClasses start x.1)) (pay start x.1) (List.ofFn x.2)))=_
  congr 1
  funext start
  rw [prob_prod (fun (t : Draws u v raw) (w : Word fuel)=>
    readEvent (visible start (endpointClasses start t)) (pay start t) (List.ofFn w))]
  change avg (fun t=>prob (fun w : Word fuel=>readEvent (visible start (endpointClasses start t))
    (pay start t) (List.ofFn w)))=_
  simp_rw [read_mass _ _ fuel (fits _ _)]

omit [NeZero (u*v)] in
theorem leaf_and {A : Type*} {fuel : ℕ} (visible : Classes u v→Draws u v raw→Reader A)
    (p q : Classes u v→Draws u v raw→A→Prop) (x : Seeded (Classes u v) raw fuel) :
    leaf visible (fun start t a=>p start t a ∧ q start t a) x ↔ leaf visible p x ∧ leaf visible q x := by
  constructor
  · rintro ⟨a,tail,read,yes₁,yes₂⟩
    exact ⟨⟨a,tail,read,yes₁⟩,⟨a,tail,read,yes₂⟩⟩
  · rintro ⟨⟨a,tail,read,yes₁⟩,⟨b,rest,check,yes₂⟩⟩
    have same := (Prod.mk.inj (Option.some.inj (read.symm.trans check))).1
    subst b
    exact ⟨a,tail,read,yes₁,yes₂⟩

/-- Integrate the physical CRT receipt over the common admitted ideal
fibre and then average over the first, shared class. -/
theorem crt_half {A : Type*} (fuel budget : ℕ) (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    (visible : Classes u v→Draws u v raw→Reader A) (ready : Classes u v→Draws u v raw→A→Prop)
    (out : Classes u v→Draws u v raw→A→Store ReachedBandPrivateDriverCm.Tape Cell)
    (fits : ∀ start ends,(visible start ends).depth≤fuel)
    (receipt : ∀ start ends,∀ [Nonempty (Wave3GCRTEndpointCertificate.Fibre start ends)],
      ∀ a,ready start ends a → Nonempty (ReachedNarrowCRTPhysicalCm.Receipt start ends budget
        (fun t=>out start (fun i=>(t i).val) a))) :
    (1/2:ℝ)*prob (leaf (fuel:=fuel) visible (fun start t=>ready start (endpointClasses start t)))≤
      prob (leaf (fuel:=fuel) visible (fun start t a=>ready start (endpointClasses start t) a ∧ wins (out start t a))) := by
  rw [leaf_mass fuel visible _ fits,leaf_mass fuel visible _ fits]
  have point (start : Classes u v) := endpoint_average start (visible start) (ready start)
    (fun t a=>wins (out start t a)) (by
      intro ends finite live a accepted
      obtain ⟨r⟩ := @receipt start ends live a accepted
      exact ReachedNarrowCRTPhysicalCm.receipt_half start odd cop budget _ r)
  unfold avg
  rw [←mul_div_assoc,Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun start _=>point start)) (Nat.cast_nonneg _)

/-- The CRT comparison contributes half of the ready mass. A cutoff
spill or any other accounted reconstruction exclusion has its own
3/50 allowance on the same admitted product. -/
theorem reconstruction_charge {X : Type*} [Fintype X] (admit ready compare spill failed : X→Prop)
    (inAdmit : ∀ x,ready x→admit x)
    (crt : (1/2:ℝ)*prob ready≤prob (fun x=>ready x ∧ compare x))
    (overflow : prob spill≤(3/50:ℝ)*prob admit)
    (covers : ∀ x,admit x ∧ failed x → (ready x ∧ ¬compare x) ∨ spill x) :
    prob (fun x=>admit x ∧ failed x)≤Wave3GConstantBatch.phasePrice .reconstruction*prob admit := by
  have cover := (prob_mono covers).trans (prob_or (fun x=>ready x ∧ ¬compare x) spill)
  have included := prob_mono inAdmit
  change _≤(14/25:ℝ)*prob admit
  linarith only [cover,included,crt,overflow,probability_split ready compare]

/-- Final ideal floor for the one Boolean plan. The model labels are used
only to subtract probabilities inside the uniform product. -/
theorem winning_floor {C E : Type} [Fintype C] [Fintype E] [Nonempty E] {n fuel : ℕ}
    (coordinate : C≃E) (next : E→Plan E n)
    (fits : ∀ c (t : Fin n→E),(fixed (next c) t).depth≤fuel)
    (admit : Seeded C n fuel→Prop) (failed : Phase→Seeded C n fuel→Prop)
    (lower : ℝ) (admitted : lower≤prob admit)
    (covers : ∀ x,admit x → ¬seedWins coordinate next x → ∃ p,failed p x)
    (prices : ∀ p,prob (fun x=>admit x ∧ failed p x)≤Wave3GConstantBatch.phasePrice p*prob admit) :
    (1/25:ℝ)*lower ≤ ideal (.ask next) := by
  rw [ideal_seeded coordinate next fuel fits]
  exact (mul_le_mul_of_nonneg_left admitted (by norm_num)).trans
    (five_subtractions admit (seedWins coordinate next) failed covers prices)

/-- Combine the four early ideal prices and the actual reached CRT
comparison into the one winning floor for the scheduled native plan. -/
theorem winning_with_crt {A : Type*} {E : Type} [Fintype E] [Nonempty E] {fuel : ℕ}
    (coordinate : Classes u v≃E) (next : E→Plan E raw)
    (planFits : ∀ c (t : Fin raw→E),(fixed (next c) t).depth≤fuel)
    (budget : ℕ) (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    (visible : Classes u v→Draws u v raw→Reader A) (ready : Classes u v→Draws u v raw→A→Prop)
    (out : Classes u v→Draws u v raw→A→Store ReachedBandPrivateDriverCm.Tape Cell)
    (publicFits : ∀ start ends,(visible start ends).depth≤fuel)
    (receipt : ∀ start ends,∀ [Nonempty (Wave3GCRTEndpointCertificate.Fibre start ends)],
      ∀ a,ready start ends a → Nonempty (ReachedNarrowCRTPhysicalCm.Receipt start ends budget
        (fun t=>out start (fun i=>(t i).val) a)))
    (admit spill : Seeded (Classes u v) raw fuel→Prop) (failed : Phase→Seeded (Classes u v) raw fuel→Prop)
    (lower : ℝ) (admission : lower≤prob admit)
    (covers : ∀ x,admit x → ¬seedWins coordinate next x → ∃ p,failed p x)
    (before : ∀ p,p≠.reconstruction →
      prob (fun x=>admit x ∧ failed p x)≤Wave3GConstantBatch.phasePrice p*prob admit)
    (readyAdmitted : ∀ x,leaf visible (fun start t=>ready start (endpointClasses start t)) x→admit x)
    (clockMiss : prob spill≤(3/50:ℝ)*prob admit)
    (reconstruction : ∀ x,admit x ∧ failed .reconstruction x →
      (leaf visible (fun start t=>ready start (endpointClasses start t)) x ∧
        ¬leaf visible (fun start t a=>wins (out start t a)) x) ∨ spill x) :
    (1/25:ℝ)*lower ≤ ideal (.ask next) := by
  apply winning_floor coordinate next planFits admit failed lower admission covers
  intro p
  by_cases last : p=.reconstruction
  · subst p
    apply reconstruction_charge admit _ _ spill (failed .reconstruction) readyAdmitted _ clockMiss reconstruction
    have half := crt_half fuel budget odd cop visible ready out publicFits receipt
    apply half.trans_eq
    apply congrArg prob
    funext x
    exact propext (leaf_and visible (fun start t=>ready start (endpointClasses start t))
      (fun start t a=>wins (out start t a)) x)
  · exact before p last

end CofinalIdealWinningFloorCm

#print axioms CofinalIdealWinningFloorCm.ideal_seeded
#print axioms CofinalIdealWinningFloorCm.product_after_prefix
#print axioms CofinalIdealWinningFloorCm.five_subtractions
#print axioms CofinalIdealWinningFloorCm.conditional_stage
#print axioms CofinalIdealWinningFloorCm.crt_half
#print axioms CofinalIdealWinningFloorCm.reconstruction_charge
#print axioms CofinalIdealWinningFloorCm.winning_floor
#print axioms CofinalIdealWinningFloorCm.winning_with_crt
