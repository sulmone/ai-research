/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridMarkedGateCm
public import DescendantRecurrence
import all DescendantRecurrence

@[expose] public section

/-! Erase the exact entered children from the marked Main carrier.
The clean mask is on the same field and uses its ordinary cofactor. -/
noncomputable section
namespace MainHybridMarkedCleanCm

open Finset FifthIncoming
open BitYSource.Rank (Request)
open FieldIncidences (Point atChild)
open FifthPrintedGateWiring (accepts)
open FifthSourceIncidence (pointSlope)
open MainParentChildIncidences (carrier)
open MainInternalChildLoop (ordered orderedEntry)
open MainHybridMarkedGateCm (rationalPoints ordinaryPoints ordinary_subset)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 5600000

variable {N : ℕ}

def keys (r : Request N) : Finset ℕ := (Ioc r.params.base r.params.Y).filter Nat.Prime

def clean (r : Request N) (s : ZMod r.s.q) (bad : ∀ q : ℕ, ZMod q → Prop) : Finset Point :=
  DescendantRecurrence.clean r.F (carrier r.params.y r.s.M r.s.V r.s.Q r.s.r) r.params.Y r.s.q s.val
    (keys r) (fun q t => bad q (t:ZMod q))

def loss (r : Request N) (s : ZMod r.s.q) (bad : ∀ q : ℕ, ZMod q → Prop) : ℝ :=
  ∑ q∈keys r, ∑ t∈range q, if bad q (t:ZMod q) then
    (FieldIncidences.X r.F (carrier r.params.y r.s.M r.s.V r.s.Q r.s.r) r.params.Y r.s.q s.val q t:ℝ) else 0

theorem subset (r : Request N) (s : ZMod r.s.q) (bad : ∀ q : ℕ, ZMod q→Prop) :
    clean r s bad⊆ordinaryPoints r s := filter_subset _ _

theorem clean_count (r : Request N) (s : ZMod r.s.q) (bad : ∀ q : ℕ, ZMod q→Prop) {μ : ℝ}
    (ordinary : μ/2≤((ordinaryPoints r s).card:ℝ)) (erasure : loss r s bad≤μ/4) :
    μ/4≤((clean r s bad).card:ℝ) := by
  have count := DescendantRecurrence.lost r.F (carrier r.params.y r.s.M r.s.V r.s.Q r.s.r) r.params.Y
    r.s.q s.val (keys r) (fun q t => bad q (t:ZMod q))
  change ((ordinaryPoints r s).card:ℝ)≤(clean r s bad).card+loss r s bad at count
  linarith only [count,ordinary,erasure]

theorem ordered_good (r : Request N) (s : ZMod r.s.q) (bad : ∀ q : ℕ, ZMod q→Prop)
    (prime : r.s.q.Prime) (hq : r.s.Q∈fieldPrimes r.s.M) (hr : r.s.r∈offsets r.s.M)
    (marked : FieldIncidences.isRoot r.F r.s.q s.val) (gap : r.params.Y≤r.s.V/2)
    {v : Point} (hv : v∈clean r s bad) {fs : SmallPart.Factors}
    (accepted : accepts r.params.Y (r.task true v).b fs) {q : ℕ} (needed : q∈ordered r.params.base r.params.bad fs) :
    q.Prime ∧ q∈keys r ∧ FieldIncidences.isRoot r.F q (pointSlope q v).val ∧ ¬bad q (pointSlope q v) := by
  obtain ⟨above,_,k,mem⟩ := orderedEntry needed
  obtain ⟨qp,small,kp⟩ := accepted.2.1 (q,k) mem
  have inKeys : q∈keys r := mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,small⟩,qp⟩
  have vr := ordinary_subset r s prime hq hr marked (subset r s bad hv)
  have vb := (mem_product.mp (mem_filter.mp vr).1).2
  have den := (denominatorData vb).2.1
  have unit : v.2.Coprime q := (primeCoprime qp (denominatorData vb).1 (small.trans_lt (gap.trans_lt den))).symm
  have divided : q∣FieldIncidences.norm r.F v/r.s.q := by
    have d : q∣(r.task true v).b := accepted.2.2 ▸ MainTopChildWitness.entryDivides mem kp
    simpa [Request.task,BitPrivateInternalInput.norm_eq] using d
  have original : r.s.q∣FieldIncidences.norm r.F v := by
    have hit := subset r s bad hv
    exact (mem_filter.mp (mem_filter.mp hit).1).2.2.1
  let fact : Fact q.Prime := ⟨qp⟩
  have root := (FieldIncidences.rootAtSlope r.F v unit).mp (divided.trans (Nat.div_dvd_of_dvd original))
  have residue : (pointSlope q v).val<q := by exact ZMod.val_lt _
  have incidence : atChild r.F r.s.q q (pointSlope q v).val v := ⟨unit,rfl,divided⟩
  have avoids := (mem_filter.mp hv).2 q inKeys _ (mem_range.mpr residue) incidence
  refine ⟨qp,inKeys,?_,by simpa only [ZMod.natCast_zmod_val] using avoids⟩
  simpa only [FieldIncidences.slope,pointSlope,div_eq_mul_inv] using root

end MainHybridMarkedCleanCm

#print axioms MainHybridMarkedCleanCm.clean_count
#print axioms MainHybridMarkedCleanCm.ordered_good
