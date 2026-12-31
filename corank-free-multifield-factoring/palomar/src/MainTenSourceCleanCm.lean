/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourceGateCm
public import MainTenSourceErasureRateCm

@[expose] public section

/-! Every child requested by a surviving original root point has its
actual argument and slope in the measured child mask. -/
noncomputable section
namespace MainTenSourceCleanCm

open Finset FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (points physical)
open BitYSource.Rank (Request)
open FieldIncidences (Point)
open MainInternalChildLoop (ordered)
open MainInternalChildLoop (orderedEntry)
open FifthPrintedGateWiring (accepts)
open FifthSourceIncidence (pointSlope)
open MainTenSourceGateCm (rational ordinary)
open Wave3GMainRetimedIncidence (ordinaryPoints lostPoints)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 5100000

variable {N : ℕ}

def clean (r : Request N) (bad : ∀ q : ℕ,ZMod q→Prop) : Finset Point :=
  (ordinary r).filter (fun v=> ∀ q∈MainHybridMarkedCleanCm.keys r,q∣FieldIncidences.norm r.F v → ¬bad q (pointSlope q v))

theorem subset (r : Request N) (bad : ∀ q : ℕ,ZMod q→Prop) : clean r bad⊆ordinary r := filter_subset _ _

theorem orderedGood (r : Request N) (bad : ∀ q : ℕ,ZMod q→Prop) (pp : r.params.p.Prime)
    (hQ : r.s.Q∈fieldPrimes r.s.M) (hr : r.s.r∈offsets r.s.M) (fit : r.params.Y≤r.s.V/2)
    {v : Point} (hv : v∈clean r bad) {fs : SmallPart.Factors}
    (accepted : accepts r.params.Y (r.task false v).b fs) {q : ℕ} (needed : q∈ordered r.params.base r.params.bad fs) :
    q.Prime ∧ q∈MainHybridMarkedCleanCm.keys r ∧ FieldIncidences.isRoot r.F q (pointSlope q v).val ∧
      ¬bad q (pointSlope q v) := by
  obtain ⟨above,_,k,mem⟩ := orderedEntry needed
  obtain ⟨qp,small,kp⟩ := accepted.2.1 (q,k) mem
  have key : q∈MainHybridMarkedCleanCm.keys r := mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,small⟩,qp⟩
  have carrier : v∈points r.params.y r.s.M r.s.V r.params.p r.s.Q r.s.r := (mem_filter.mp (subset r bad hv)).1
  obtain ⟨_,_,_,_,den,_,_,_⟩ := physical pp.pos hQ hr carrier
  have smaller := small.trans_lt (fit.trans_lt (denominatorData den).2.1)
  have cop := (primeCoprime qp (denominatorData den).1 smaller).symm
  have divs : q∣FieldIncidences.norm r.F v := by
    have hit : q∣(r.task false v).b := accepted.2.2 ▸ MainTopChildWitness.entryDivides mem kp
    simpa [Request.task,BitPrivateInternalInput.norm_eq] using hit
  let _ : Fact q.Prime := ⟨qp⟩
  have root := (FieldIncidences.rootAtSlope r.F v cop).mp divs
  refine ⟨qp,key,?_,(mem_filter.mp hv).2 q key divs⟩
  simpa only [FieldIncidences.slope,pointSlope,div_eq_mul_inv] using root

private theorem norm_cast {d e : ℕ} (eq : d=e) (f : FieldIncidences.Form d) (v : Point) :
    FieldIncidences.norm (eq ▸ f : FieldIncidences.Form e) v = FieldIncidences.norm f v := by
  cases eq
  rfl

theorem exactOrdinary (r : Request N) {n : ℕ} (deg : r.d=n+2)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (form : (deg ▸ r.F : FieldIncidences.Form (n+2))=sampledForm r.s.Q r.s.r f xs)
    (complete : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)) :
    ordinary r = ordinaryPoints n r.params.y r.params.Y r.s.M r.s.V r.params.p r.s.Q r.s.r f xs := by
  unfold ordinary rational ordinaryPoints
  rw [ite_eq_left complete]
  apply filter_congr
  intro v _
  have norm : FieldIncidences.norm r.F v=FieldIncidences.norm (sampledForm r.s.Q r.s.r f xs) v := by
    exact (norm_cast deg r.F v).symm.trans (congrArg (fun F=>FieldIncidences.norm F v) form)
  rw [norm]
  simp only [FifthOwnFieldCount.fieldValue,←complete,FieldIncidences.norm]

theorem exactClean (r : Request N) {n : ℕ} (deg : r.d=n+2)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (form : (deg ▸ r.F : FieldIncidences.Form (n+2))=sampledForm r.s.Q r.s.r f xs)
    (complete : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (bad : ∀ q : ℕ,ZMod q→Prop) :
    clean r bad =
      ordinary r \ lostPoints (fun q : {q // q∈MainHybridMarkedCleanCm.keys r}=>q.val)
        (fun q _ _ s _=>bad q.val s)
        n r.params.y r.params.Y r.s.M r.s.V r.params.p r.s.Q r.s.r f xs := by
  have norm (v : Point) : FieldIncidences.norm r.F v=FieldIncidences.norm (sampledForm r.s.Q r.s.r f xs) v := by
    exact (norm_cast deg r.F v).symm.trans (congrArg (fun F=>FieldIncidences.norm F v) form)
  have o := exactOrdinary r deg f xs form complete
  ext v
  change v∈clean r bad ↔ v∈ordinary r \ lostPoints
    (fun q : {q // q∈MainHybridMarkedCleanCm.keys r}=>q.val)
    (fun q _ _ s _=>bad q.val s) n r.params.y r.params.Y r.s.M r.s.V r.params.p r.s.Q r.s.r f xs
  constructor
  · intro hv
    obtain ⟨base,valid⟩ := mem_filter.mp hv
    refine mem_sdiff.mpr ⟨base,?_⟩
    intro erased
    simp only [lostPoints,mem_filter] at erased
    obtain ⟨_,q,divs,fail⟩ := erased
    exact valid q.val q.property ((norm v).symm ▸ divs) fail
  · intro hv
    obtain ⟨base,notErased⟩ := mem_sdiff.mp hv
    refine mem_filter.mpr ⟨base,?_⟩
    intro q key divides failed
    apply notErased
    simp only [lostPoints,mem_filter]
    exact ⟨o ▸ base,⟨⟨q,key⟩,norm v ▸ divides,failed⟩⟩

end MainTenSourceCleanCm

#print axioms MainTenSourceCleanCm.orderedGood
#print axioms MainTenSourceCleanCm.exactClean
