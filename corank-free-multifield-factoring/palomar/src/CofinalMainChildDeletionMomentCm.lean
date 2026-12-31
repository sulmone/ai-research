/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainRootRequestGeometryCm
public import CofinalMainMomentSlackCm
public import MainMarkedRecognitionUnionCm
public import Batteries.Tactic.OpenPrivate
import all Wave3GPrivateTenDescendants

@[expose] public section

/-! The actual root omits points whose reached child has excessive
failure. Its literal deleted set is the set counted by the checked
finite-law erasure moment on the same sample. -/
noncomputable section
namespace CofinalMainChildDeletionMomentCm

open BitTape Filter Finset Real IntegerInputScales FiniteExpectation
open FairStoppedSuffix.Reader
open BitTape.Private.Entry (Setting)
open FifthIncoming (sampledForm fieldPrimes offsets sourcePrimes sourcePrimeData envSize)
open FifthIncomingPublic (BaseFamily)
open FifthOwnRationalPopulation (rationalCutoff reference)
open Wave3GPrivateTenMainInputs (law degree fieldHeight width base)
open CofinalMainRootRequestGeometryCm (request tag rootWidth rootCutoff)
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open MainTenSourceGateCm (ordinary)
open MainTenSourceCleanCm (clean)
open MainMarkedLateTotalErasureCm (Key children)
open MainHybridFairReaderCm (child)
open MainHybridFrameDebitCm (failed)
open MainInternalDepthFirst (budgetScale)
open Wave3GMainRetimedIncidence (lostPoints rawLoss)
open Wave3GPrivateTenCentered (bands primes)
open MainPrivateWindowReciprocal (octave)
open MainUnmarkedCoefficientPairCm (anchorRef)
open MainMarkedReaderStepCm (label label_sum)
open private slot_correct from Wave3GPrivateTenDescendants
open scoped Classical BigOperators Polynomial

set_option autoImplicit false
set_option maxRecDepth 37000
set_option maxHeartbeats 8100000

/-- The test is fixed for a tag before summing over its parent primes. -/
def childMiss {N k : ℕ} (B : ℚ) (i : Fin 10) (a : Setting k N) (q : ℕ) (s : ZMod q) : Prop :=
  1/(budgetScale N:ℝ) <
    (child (MainRetimedMarkedReserveCm.plan N B) a false N.size.size (route10 i) q s).mean failed


def childBad {N k : ℕ} (B : ℚ) (i : Fin 10) (a : Setting k N) (q : ℕ) (s : ZMod q) : Prop :=
  childMiss B i a q s ∨ NumericalPrimeBands.bad q

def sampleMiss {N k : ℕ} (B : ℚ) (i : Fin 10)
    (recover : ℕ → ℕ → List (Option ℤ) → Option (Setting k N))
    (q : ℕ) (Q offset : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : Prop :=
  match recover Q offset xs with
  | none => False
  | some a => childMiss B i a q s

def sampleBad {N k : ℕ} (B : ℚ) (i : Fin 10)
    (recover : ℕ → ℕ → List (Option ℤ) → Option (Setting k N))
    (q : Key B N (levelBits N (route10 i+1))) (Q offset : ℕ) (s : ZMod q.val) (xs : List (Option ℤ)) : Prop :=
  match recover Q offset xs with
  | none => False
  | some a => childBad B i a q.val s

theorem child_paid {N k : ℕ} (B : ℚ) (a : Setting k N) (p q : ℕ) (s : ZMod q)
    (good : ¬childBad B (tag N B p) a q s) :
    (child (MainRetimedMarkedReserveCm.plan N B) a false N.size.size
      (RetimedMainCallbackCm.routes ((MainRetimedMarkedReserveCm.plan N B).tag p)) q s).mean failed ≤
      1/(budgetScale N:ℝ) :=
  le_of_not_gt (fun failure => good (Or.inl failure))

theorem keys_exact {N k : ℕ} (B : ℚ) (a : Setting k N) (p : ℕ) (i : Fin 10) (selected : tag N B p=i) :
    MainHybridMarkedCleanCm.keys (request B a p) = children B N (levelBits N (route10 i+1)) := by
  have floorEq : 2^base N B=LatePrivateCutoffs.units B N := by
    unfold base LatePrivateCutoffs.units
    rw [Nat.size_pow,Nat.add_sub_cancel]
  change ((Ioc (2^base N B) (rootCutoff N B p)).filter Nat.Prime) = _
  simp only [floorEq,rootCutoff,selected,children]

theorem deleted {N k : ℕ} (B : ℚ) (a : Setting k N) (p : ℕ) (i : Fin 10)
    (selected : tag N B p=i)
    (recover : ℕ → ℕ → List (Option ℤ) → Option (Setting k N))
    (recorded : recover a.s.Q a.s.r a.s.xs=some a)
    (complete : a.s.xs = VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (a.s.n+2) a.s.xs)) :
    let req := request B a p
    ordinary req \ clean req (childBad B i a) =
      lostPoints (fun q : Key B N (levelBits N (route10 i+1)) => q.val) (sampleBad B i recover)
        a.s.n (rationalCutoff N) (2^levelBits N (route10 i+1)) (fieldHeight N)
        (width N B (levelBits N (route10 i))) p a.s.Q a.s.r a.s.f a.s.xs := by
  intro req
  have keys := keys_exact B a p i selected
  have ordinarySet := CofinalMainRootRequestGeometryCm.ordinary_eq B a p complete
  rw [rootCutoff,rootWidth,selected] at ordinarySet
  ext v
  unfold MainTenSourceCleanCm.clean lostPoints
  rw [Finset.mem_sdiff]
  simp only [mem_filter, ←ordinarySet]
  have norm : FieldIncidences.norm req.F v =
      FieldIncidences.norm (sampledForm a.s.Q a.s.r a.s.f a.s.xs) v := rfl
  constructor
  · rintro ⟨found,notClean⟩
    refine ⟨found,?_⟩
    by_contra noKey
    apply notClean
    refine ⟨found,?_⟩
    intro q listed divides rejected
    have childKey : q∈children B N (levelBits N (route10 i+1)) := keys ▸ listed
    exact noKey ⟨⟨q,childKey⟩,divides,by simpa only [sampleBad,recorded] using rejected⟩
  · rintro ⟨found,⟨q,divides,rejected⟩⟩
    refine ⟨found,?_⟩
    rintro ⟨_,whole⟩
    have key : q.val∈MainHybridMarkedCleanCm.keys req := keys.symm ▸ q.property
    exact whole q.val key divides (by simpa only [sampleBad,recorded] using rejected)


theorem clean_count {N k : ℕ} (B : ℚ) (a : Setting k N) (p : ℕ) (i : Fin 10)
    (selected : tag N B p=i)
    (recover : ℕ → ℕ → List (Option ℤ) → Option (Setting k N))
    (recorded : recover a.s.Q a.s.r a.s.xs=some a)
    (complete : a.s.xs = VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (a.s.n+2) a.s.xs)) :
    let req := request B a p
    (clean req (childBad B i a)).card +
      (lostPoints (fun q : Key B N (levelBits N (route10 i+1)) => q.val) (sampleBad B i recover)
        a.s.n (rationalCutoff N) (2^levelBits N (route10 i+1)) (fieldHeight N)
        (width N B (levelBits N (route10 i))) p a.s.Q a.s.r a.s.f a.s.xs).card = (ordinary req).card := by
  intro req
  rw [←deleted B a p i selected recover recorded complete,add_comm]
  exact card_sdiff_add_card_eq_card (MainTenSourceCleanCm.subset req (childBad B i a))

/-- All primes of one admitted dyadic octave select the same native child. -/
theorem octave_tag (B : ℚ) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : Fin 10) (s : ℕ), s∈bands N i →
      ∀ p∈sourcePrimes (2^(s-1)), tag N B p=i := by
  filter_upwards [Wave3GPrivateTenBoxes.cutoffs,Wave3GPrivateTenCentered.actual_ten_windows,
    eventually_gt_atTop (0:ℕ)] with N ⟨_,bounds,_⟩ ⟨_,separate,_⟩ positive
  intro i s hs p belong
  have sOne : 1 ≤ s := (by decide : 1 ≤ 4).trans (bounds ⟨i,s,hs⟩).1
  have upper : 2*2^(s-1)=2^s := by
    rw [Nat.mul_comm 2,←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel sOne]
  have inOctave : p∈octave s := by
    simpa only [sourcePrimes,octave,upper] using belong
  have inWindow : p∈primes N i := mem_biUnion.mpr ⟨s,hs,inOctave⟩
  change RetimedMainTagCm.tag N p=i
  rw [RetimedMainTagAgreementCm.tag_eq positive (sourcePrimeData belong).1]
  exact slot_correct separate i inWindow

def measured {N k : ℕ} (B : ℚ) (i : Fin 10) (P : ℕ) (τ : ℕ→ℝ)
    (a : Setting k N) : ℝ :=
  ∑ p∈sourcePrimes P,
    ((ordinary (request B a p) \ clean (request B a p) (childBad B i a)).card:ℝ) /
      ((sourcePrimes P).card*τ p)

theorem measured_eq {N k : ℕ} (B : ℚ) (i : Fin 10) (P : ℕ) (τ : ℕ→ℝ)
    (a : Setting k N) (allTags : ∀ p∈sourcePrimes P,tag N B p=i)
    (recover : ℕ → ℕ → List (Option ℤ) → Option (Setting k N))
    (recorded : recover a.s.Q a.s.r a.s.xs=some a)
    (complete : a.s.xs = VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (a.s.n+2) a.s.xs)) :
    measured B i P τ a =
      rawLoss (fun q : Key B N (levelBits N (route10 i+1)) => q.val) (sampleBad B i recover)
        a.s.n (rationalCutoff N) (2^levelBits N (route10 i+1)) (fieldHeight N)
        (width N B (levelBits N (route10 i))) P a.s.Q a.s.r τ a.s.f a.s.xs := by
  unfold measured rawLoss
  apply sum_congr rfl
  intro p belong
  rw [deleted B a p i (allTags p belong) recover recorded complete]

/-- The installed setting carries this exact address, offset, base form
and completed coefficient sample. -/
structure SampleAgreement {N k n : ℕ} (a : Setting k N)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (z : PhysicalRootedLaw.Tape) : Prop where
  deg : a.s.n=n
  address : a.s.Q=z.1.1
  offset : a.s.r=z.1.2
  coefficients : a.s.xs=z.2
  form : (deg ▸ a.s.f : FieldIncidences.Form (n+2))=f z.1.1 z.1.2
  complete : a.s.xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (a.s.n+2) a.s.xs)

def physicalLoad {N k : ℕ} (B : ℚ) (i : Fin 10) (P : ℕ) (τ : ℕ→ℝ)
    (recover : ℕ → ℕ → List (Option ℤ) → Option (Setting k N))
    (z : PhysicalRootedLaw.Tape) : ℝ :=
  ((recover z.1.1 z.1.2 z.2).map (measured B i P τ)).getD 0

def analyticLoad {N k n : ℕ} (B : ℚ) (i : Fin 10) (P : ℕ) (τ : ℕ→ℝ)
    (recover : ℕ → ℕ → List (Option ℤ) → Option (Setting k N))
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (z : PhysicalRootedLaw.Tape) : ℝ :=
  rawLoss (fun q : Key B N (levelBits N (route10 i+1)) => q.val) (sampleBad B i recover)
    n (rationalCutoff N) (2^levelBits N (route10 i+1)) (fieldHeight N)
    (width N B (levelBits N (route10 i))) P z.1.1 z.1.2 τ (f z.1.1 z.1.2) z.2

theorem agreement {N k n : ℕ} (B : ℚ) (i : Fin 10) (P : ℕ) (τ : ℕ→ℝ)
    (allTags : ∀ p∈sourcePrimes P,tag N B p=i)
    (recover : ℕ → ℕ → List (Option ℤ) → Option (Setting k N))
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (z : PhysicalRootedLaw.Tape)
    (same : ∀ a, recover z.1.1 z.1.2 z.2=some a → SampleAgreement a f z) :
    physicalLoad B i P τ recover z=analyticLoad B i P τ recover f z := by
  cases selected : recover z.1.1 z.1.2 z.2 with
  | none =>
    simp only [physicalLoad,selected,Option.map_none,Option.getD_none]
    symm
    unfold analyticLoad rawLoss
    apply sum_eq_zero
    intro p _
    simp [lostPoints,sampleBad,selected]
  | some a =>
    obtain ⟨deg,address,offset,coefficients,form,complete⟩ := same a selected
    subst n
    have recorded : recover a.s.Q a.s.r a.s.xs=some a := by
      rwa [address,offset,coefficients]
    have measuredSample := measured_eq B i P τ a allTags recover recorded complete
    change a.s.f=f z.1.1 z.1.2 at form
    rw [address,offset,coefficients,form] at measuredSample
    simpa only [physicalLoad,analyticLoad,selected,Option.map_some,Option.getD_some] using measuredSample

/-- Transfer the checked moment to the actual deleted counts with the
same law, same dyadic bin and same reference weight. -/
theorem measured_moment {N k n : ℕ} (B : ℚ) (i : Fin 10) (P : ℕ) (τ : ℕ→ℝ)
    (large : 64 ≤ N.size) (env : 0<envSize (fieldHeight N))
    (allTags : ∀ p∈sourcePrimes P,tag N B p=i)
    (recover : ℕ → ℕ → List (Option ℤ) → Option (Setting k N))
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (same : ∀ z∈(law N B large env).support, ∀ a,
      recover z.1.1 z.1.2 z.2=some a → SampleAgreement a f z)
    (moment : (law N B large env).mean (analyticLoad B i P τ recover f) ≤
      (D N)^(-IntegerInputScales.B N)) :
    (law N B large env).mean (physicalLoad B i P τ recover) ≤
      (D N)^(-IntegerInputScales.B N) := by
  have eq := (law N B large env).congr
    (fun z hz => agreement B i P τ allTags recover f z (same z hz))
  rw [eq]
  exact moment



/-- The exact numeric exclusion adds only the already paid recognition
debit on the same rooted sample law. -/
theorem union_debit (rh : RiemannHypothesis) {B : ℚ} (low : (9508/10000:ℝ) ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : Fin 10) (n k : ℕ),
      let e' := levelBits N (route10 i+1)
      e' ≤ FifthWindowCase.topBits N → n+2=degree N →
      ∀ (large : 64 ≤ N.size) (env : 0<envSize (fieldHeight N))
        (f : ℕ→ℕ→FieldIncidences.Form (n+2))
        (recover : ℕ → ℕ → List (Option ℤ) → Option (Setting k N)),
      let L := law N B large env
      (∑ q : Key B N e',PhysicalRootedLaw.count L (PhysicalRootedLaw.mark f)
        (fun z=>if sampleMiss B i recover q.val z.1.1.1 z.1.1.2 z.2 z.1.2 then (1:ℝ) else 0)/q.val)≤
        (D N)^(-(5/2:ℝ)*IntegerInputScales.B N) →
      (∑ q : Key B N e',PhysicalRootedLaw.count L (PhysicalRootedLaw.mark f)
        (fun z=>if sampleBad B i recover q z.1.1.1 z.1.1.2 z.2 z.1.2 then (1:ℝ) else 0)/q.val)≤
        2*(D N)^(-(5/2:ℝ)*IntegerInputScales.B N) := by
  filter_upwards [MainMarkedRecognitionDebitCm.paid rh low,IntegerInputScales.schedule 1]
    with N recognition sched
  intro i n k e' top deg large env f recover L misses
  let S := children B N e'
  let T := Key B N e'
  let pay (q : T) (pred : ℕ→ℕ→ZMod q.val→List (Option ℤ)→Prop) :=
    PhysicalRootedLaw.count L (PhysicalRootedLaw.mark f)
      (fun z=>if pred z.1.1.1 z.1.1.2 z.2 z.1.2 then (1:ℝ) else 0)/q.val
  have prime (q : T) : q.val.Prime := (mem_filter.mp q.property).2
  have label_eq (q : T) (pred : ℕ→ℕ→ZMod q.val→List (Option ℤ)→Prop) :
      label L f pred=pay q pred := by
    unfold label
    rw [dite_eq_left (prime q)]
  have fee : (∑ q : T,label L f (fun _ _ (_ : ZMod q.val) _=>NumericalPrimeBands.bad q.val))≤
      (D N)^(-6*IntegerInputScales.B N) := by
    rw [show (univ : Finset T)=S.attach from Finset.univ_eq_attach S,
      sum_attach S (fun q => label L f (fun _ _ (_ : ZMod q) _ => NumericalPrimeBands.bad q))]
    exact recognition e' top n deg large env f
  have splitBad (q : T) : pay q (sampleBad B i recover q)≤
      pay q (sampleMiss B i recover q.val)+label L f (fun _ _ (_ : ZMod q.val) _=>NumericalPrimeBands.bad q.val) := by
    rw [←label_eq q (sampleBad B i recover q),←label_eq q (sampleMiss B i recover q.val)]
    apply le_trans _ (MainMarkedRecognitionUnionCm.label_or L f (sampleMiss B i recover q.val)
      (fun _ _ _ _=>NumericalPrimeBands.bad q.val) (prime q))
    rw [label_sum L f _ (prime q),label_sum L f _ (prime q)]
    apply L.mono
    intro z _
    apply sum_le_sum
    intro t _
    have implies : sampleBad B i recover q z.1.1 z.1.2 (t:ZMod q.val) z.2 →
        sampleMiss B i recover q.val z.1.1 z.1.2 (t:ZMod q.val) z.2 ∨ NumericalPrimeBands.bad q.val := by
      cases seen : recover z.1.1 z.1.2 z.2 <;> simp [sampleBad,sampleMiss,childBad,seen]
    by_cases bad : FifthIncomingPublic.marked z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod q.val) z.2 ∧
        sampleBad B i recover q z.1.1 z.1.2 (t:ZMod q.val) z.2
    · rw [ite_eq_left bad,ite_eq_left ⟨bad.1,implies bad.2⟩]
    · simp only [ite_eq_right bad]
      split <;> positivity
  have D2 : (2:ℝ) ≤ D N := (by norm_num : (2:ℝ)≤8000000).trans sched.1
  have D1 : 1 ≤ D N := one_le_two.trans D2
  have b1 : 1 ≤ IntegerInputScales.B N := sched.2.2.2.2.1
  have smaller : (D N)^(-6*IntegerInputScales.B N)≤(D N)^(-(5/2:ℝ)*IntegerInputScales.B N) :=
    rpow_le_rpow_of_exponent_le D1 (by linarith only [b1])
  change (∑ q : T,pay q (sampleBad B i recover q)) ≤ _
  calc
    _ ≤ ∑ q : T,(pay q (sampleMiss B i recover q.val)+
        label L f (fun _ _ (_ : ZMod q.val) _=>NumericalPrimeBands.bad q.val)) :=
      sum_le_sum (fun q _=>splitBad q)
    _ ≤ (D N)^(-(5/2:ℝ)*IntegerInputScales.B N)+(D N)^(-6*IntegerInputScales.B N) := by
      rw [sum_add_distrib]
      exact add_le_add misses fee
    _ ≤ 2*(D N)^(-(5/2:ℝ)*IntegerInputScales.B N) := by linarith only [smaller]

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (low : (9508/10000:ℝ) ≤ B) (high : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : Fin 10) (s n : ℕ), s∈bands N i →
      let e := levelBits N (route10 i)
      let e' := levelBits N (route10 i+1)
      let P := 2^(s-1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      let τ := fun p=>reference y M V p * anchorRef B N n e e'
      n+2=degree N → MainRetimedCutRecurrenceCm.base N B ≤ e → y ≤ P →
      ∀ (large : 64 ≤ N.size) (env : 0<envSize M) {g : Polynomial (ZMod 2)}
        (family : BaseFamily N n M g), Irreducible g → g.Monic → g.natDegree=n+2 →
        (∀ p∈sourcePrimes P,N.Coprime p) →
        (∀ l : ℕ,l.Prime → l ≤ y → ¬l∣N) →
        (∀ q : Key B N e',2<q.val ∧ ¬q.val∣N) →
        (∀ p∈sourcePrimes P,0≤τ p) →
        (∀ Q∈fieldPrimes M,∀ r∈offsets M,FieldIncidences.evaluation (family.form Q r) (r,Q)=(N:ℤ)) →
        ∀ (k : ℕ) (recover : ℕ → ℕ → List (Option ℤ) → Option (Setting k N)),
        let L := law N B large env
        (∀ z∈L.support, ∀ a, recover z.1.1 z.1.2 z.2=some a → SampleAgreement a family.form z) →
        (∑ q : Key B N e',PhysicalRootedLaw.count L (PhysicalRootedLaw.mark family.form)
          (fun z=>if sampleMiss B i recover q.val z.1.1.1 z.1.1.2 z.2 z.1.2 then (1:ℝ) else 0)/q.val)≤
          (D N)^(-(5/2:ℝ)*IntegerInputScales.B N) →
        L.mean (physicalLoad B i P τ recover)≤(D N)^(-IntegerInputScales.B N) := by
  filter_upwards [CofinalMainMomentSlackCm.reached rh grh low high,octave_tag B,union_debit rh low,
    MainMarkedEarlyLevelCm.geometry high] with N moment tags union levels
  intro i s n hs e e' P M V y τ deg baseFit yP large env g family irr monic binary cop rough child τ0 anchor
    k recover L same harmonic
  apply measured_moment B i P τ large env (tags i s hs) recover family.form same
  have route : route10 i<6 := by fin_cases i <;> decide
  obtain ⟨eq,eqNext,down,top,_,_,_,_,_,_,_⟩ := levels (route10 i) route
  change MainRetimedMarkedReserveCm.level N B (route10 i)=e at eq
  change MainRetimedMarkedReserveCm.level N B (route10 i+1)=e' at eqNext
  rw [eq,eqNext] at down
  rw [eq] at top
  exact moment i s n hs deg baseFit yP large env family irr monic binary cop rough child τ0 anchor
    (sampleBad B i recover) (union i n k (down.trans top) deg large env family.form recover harmonic)

end CofinalMainChildDeletionMomentCm

#print axioms CofinalMainChildDeletionMomentCm.child_paid
#print axioms CofinalMainChildDeletionMomentCm.deleted
#print axioms CofinalMainChildDeletionMomentCm.clean_count
#print axioms CofinalMainChildDeletionMomentCm.octave_tag
#print axioms CofinalMainChildDeletionMomentCm.measured_moment
#print axioms CofinalMainChildDeletionMomentCm.reached
#print axioms CofinalMainChildDeletionMomentCm.union_debit
