/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedTreeDebitCm
public import LateAuxiliaryExecutionCounts
import all LateAuxiliaryExecutionCounts

@[expose] public section

/-! Clean hits of the reached wide frame, with loss charged to the
same resident field and the child slope of the divided report. -/
noncomputable section
namespace WideReachedCleanDebitCm

open Finset Real FifthIncoming
open FieldIncidences (Point norm atChild)
open AuxiliaryExecutedFrame (Mode)
open AuxiliaryExecutedArguments (rational algebraic acceptedAlgebraic)
open FifthPrintedGateWiring (accepts)
open MainInternalChildLoop (ordered orderedEntry)
open FifthSourceIncidence (pointSlope)
open BitAuxiliaryNumberSchedule (Frame)
open RelaxedDispatchCm (Mount)
open WideReachedGateCm (ordinaryPoints rationalPoints admissibleMode)
open WideReachedTreeDebitCm (Good Local)
open LateAuxiliaryExecutionCounts (phase)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

variable {N : ℕ}

abbrev ChildTest := ∀ q : ℕ, ZMod q → Prop

def keys (c : Mount N) (R : Frame) : Finset ℕ :=
  (Ioc c.field.S.base R.child).filter Nat.Prime

def carrier (c : Mount N) (R : Frame) (m : Mode) : Finset Point :=
  AuxiliaryActualIncidence.carrier m.tag c.rational c.field.S.height R.width c.field.Q c.field.r

def clean (c : Mount N) (R : Frame) (m : Mode) (bad : ChildTest) : Finset Point :=
  DescendantRecurrence.clean c.field.F (carrier c R m) R.child m.parent (phase m).val
    (keys c R) (fun q t => bad q (t:ZMod q))

def loss (c : Mount N) (R : Frame) (m : Mode) (bad : ChildTest) : ℝ :=
  ∑ q∈keys c R, ∑ t∈range q, if bad q (t:ZMod q) then
    (FieldIncidences.X c.field.F (carrier c R m) R.child m.parent (phase m).val q t:ℝ) else 0

theorem subset (c : Mount N) (R : Frame) (m : Mode) (bad : ChildTest) :
    clean c R m bad⊆ordinaryPoints c R m := by
  cases m <;> exact filter_subset _ _

theorem lost (c : Mount N) (R : Frame) (m : Mode) (bad : ChildTest) :
    ((ordinaryPoints c R m).card:ℝ)≤(clean c R m bad).card+loss c R m bad := by
  cases m <;> exact DescendantRecurrence.lost _ _ _ _ _ _ _

theorem clean_count (c : Mount N) (R : Frame) (m : Mode) (bad : ChildTest) {μ : ℝ}
    (ordinary : μ/2≤((ordinaryPoints c R m).card:ℝ)) (erasure : loss c R m bad≤μ/4) :
    μ/4≤((clean c R m bad).card:ℝ) := by
  linarith only [lost c R m bad,ordinary,erasure]

theorem ordered_good (c : Mount N) (R : Frame) (m : Mode) (bad : ChildTest)
    (denominator : ∀ v∈ordinaryPoints c R m, v.2.Prime ∧ R.child<v.2)
    {v : Point} (hv : v∈clean c R m bad)
    {fs : SmallPart.Factors} (accepted : accepts R.child (algebraic m.parent c.field.F v) fs)
    {q : ℕ} (needed : q∈ordered c.field.S.base c.field.bad fs) :
    q∈keys c R ∧ FieldIncidences.isRoot c.field.F q (pointSlope q v).val ∧ ¬bad q (pointSlope q v) := by
  obtain ⟨above,_,k,entry⟩ := orderedEntry needed
  obtain ⟨dom,checked⟩ := acceptedAlgebraic accepted
  obtain ⟨prime,small,kpos⟩ := checked.2.1 (q,k) entry
  have inKeys : q∈keys c R := mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,small⟩,prime⟩
  obtain ⟨bprime,large⟩ := denominator v (subset c R m bad hv)
  have unit : v.2.Coprime q := (primeCoprime prime bprime (small.trans_lt large)).symm
  have divided : q∣norm c.field.F v/m.parent :=
    checked.2.2 ▸ MainTopChildWitness.entryDivides entry kpos
  let _ : Fact q.Prime := ⟨prime⟩
  have root := (FieldIncidences.rootAtSlope c.field.F v unit).mp (divided.trans (Nat.div_dvd_of_dvd dom))
  have hit : atChild c.field.F m.parent q (pointSlope q v).val v := ⟨unit,rfl,divided⟩
  have avoids := (mem_filter.mp hv).2 q inKeys _ (mem_range.mpr (ZMod.val_lt (pointSlope q v))) hit
  exact ⟨inKeys,by simpa only [FieldIncidences.slope,pointSlope,div_eq_mul_inv] using root,
    by simpa only [ZMod.natCast_zmod_val] using avoids⟩

theorem frame (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (c : Mount N)
    (R : Frame) (m : Mode) (rows : List Frame)
    (ready : Local c R m (clean c R m (fun q s => ¬Good c (.internal q s) (BitTape.Public.lookup q rows))))
    (denominator : ∀ v∈ordinaryPoints c R m,v.2.Prime ∧ R.child<v.2)
    (cut : R.child≤c.field.S.first.child) :
    Good c m (R::rows) := by
  rw [Good]
  let bad : ChildTest := fun q s => ¬Good c (.internal q s) (BitTape.Public.lookup q rows)
  refine ⟨clean c R m bad,ready,?_⟩
  intro v hv fs accepted q needed
  obtain ⟨mem,_,good⟩ := ordered_good c R m bad denominator hv accepted needed
  obtain ⟨⟨lo,hi⟩,prime⟩ := (mem_filter.mp mem).imp mem_Ioc.mp id
  exact ⟨(ReachedAuxiliarySource.interval_iff rh grh _ _ _).mpr ⟨prime,lo,hi.trans cut⟩,
    not_not.mp good⟩

theorem localPrices (c : Mount N) (R : Frame) (m : Mode) (bad : ChildTest)
    (prime : m.prime.Prime) (admissible : admissibleMode c.field.Q c.field.r m)
    (box : 16≤c.field.S.height*R.width) (numeric : AuxiliaryExecutedFrameGate.Numeric N R.child)
    (rationalSub : rationalPoints c R m⊆WideReachedTrialLawCm.domain c R m)
    (ordinarySub : ordinaryPoints c R m⊆rationalPoints c R m)
    (arguments : ∀ v∈ordinaryPoints c R m,
      rational m.tag c.field.Q c.field.r v≤N^3 ∧ algebraic m.parent c.field.F v≤N^3)
    {μ volume : ℝ} (inverse : 0<c.field.S.inverse) (meanPos : 0<μ)
    (ordinaryLow : μ/2≤((ordinaryPoints c R m).card:ℝ))
    (ordinaryHigh : ((ordinaryPoints c R m).card:ℝ)≤3*μ/2)
    (rational : ((rationalPoints c R m).card:ℝ)≤(c.field.S.inverse:ℝ)*μ)
    (padded : (FifthOwnRawSearch.rankSpace (WideReachedTrialLawCm.domain c R m).card:ℝ)≤4*volume+2)
    (volumeCost : 4*volume≤(c.field.S.inverse:ℝ)*μ) (erasure : loss c R m bad≤μ/4) :
    Local c R m (clean c R m bad) :=
  ⟨prime,admissible,box,numeric,rationalSub,ordinarySub,subset c R m bad,
    (fun v hv=>arguments v (subset c R m bad hv)),
    WideReachedFrameQuotaCm.prices inverse meanPos (clean_count c R m bad ordinaryLow erasure)
      ordinaryHigh rational padded volumeCost⟩

end WideReachedCleanDebitCm

#print axioms WideReachedCleanDebitCm.clean_count
#print axioms WideReachedCleanDebitCm.frame
#print axioms WideReachedCleanDebitCm.localPrices
