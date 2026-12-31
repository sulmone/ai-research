/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridMarkedCloseCm

@[expose] public section

/-! The ordinary count in the conditional Gaussian estimates is
exactly the live marked frame's finite cofactor population. -/
noncomputable section
namespace MainMarkedOrdinaryCountCm

open Finset FifthIncoming
open BitTape.Private.Entry (Setting)
open BitYSource.Rank (Request)
open RetimedMainCallbackCm (Plan)
open MainParentChildIncidences (carrier)
open FieldIncidences (Point candidates)
open FifthChildPointCase (value)
open PhysicalFiniteSampler (decode)
open VectorCoefficientLaw (listed)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 5600000

theorem count {n q y cut M V Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (x : Fin (n+2) → ℤ)
    (marked : x ∈ FifthChildRootLaw.event (Q:=Q) (r:=r) f s) :
    let F := sampledForm Q r f (listed x)
    (∑ v∈childBox q y M V Q r s, ScalarPopulations.ordinary cut (value q Q r f v x)) =
      ((candidates F (carrier y M V Q r) cut q s.val).card:ℝ) := by
  intro F
  let S := childBox q y M V Q r s
  have root : FieldIncidences.isRoot F q s.val := marked
  have box : S=FieldIncidences.incoming F (carrier y M V Q r) q s.val :=
    MainParentActualCandidates.box s F hq hr root
  have eq : S.filter (fun v => SmoothIntervals.smooth cut (value q Q r f v x)) =
      candidates F (carrier y M V Q r) cut q s.val := by
    ext v
    have val (divisor : q∣FieldIncidences.norm F v) : value q Q r f v x=FieldIncidences.norm F v/q :=
      Int.natAbs_ediv_of_dvd (Int.ofNat_dvd_left.mpr divisor)
    rw [box]
    simp only [FieldIncidences.incoming,FieldIncidences.candidates,FieldIncidences.parents,mem_filter]
    constructor
    · rintro ⟨⟨mem,unit,line,divisor⟩,smooth⟩
      exact ⟨⟨mem,unit,divisor,val divisor ▸ smooth⟩,line⟩
    · rintro ⟨⟨mem,unit,divisor,smooth⟩,line⟩
      exact ⟨⟨mem,unit,line,divisor⟩,(val divisor).symm ▸ smooth⟩
  rw [←eq]
  change (∑v∈S,if SmoothIntervals.smooth cut (value q Q r f v x) then (1:ℝ) else 0)=_
  rw [←sum_filter]
  simp

theorem resident {N k q : ℕ} (c : Plan N) (a : Setting k N) (h j : ℕ) (s : ZMod q)
    (prime : q.Prime) (geometry : MainHybridParityCm.Geometry a)
    (marked : FieldIncidences.isRoot (BitYSetup.Field.Guard.F a.s) q s.val) :
    let r := c.later a q s h j
    let x := decode (a.s.n+2) a.s.xs
    (∑ v∈MainHybridMarkedGateCm.rationalPoints r s,
      ScalarPopulations.ordinary r.params.Y (value q a.s.Q a.s.r a.s.f v x)) =
      ((MainHybridMarkedGateCm.ordinaryPoints r s).card:ℝ) := by
  intro r x
  let isPrime : Fact q.Prime := ⟨prime⟩
  exact count a.s.f s geometry.Q geometry.r x marked

end MainMarkedOrdinaryCountCm

#print axioms MainMarkedOrdinaryCountCm.resident
