module

public import MainReachedFrameParityCm
public import AuxiliaryReturnedTrace
public import Batteries.Tactic.OpenPrivate
import all MainReachedFrameParityCm
import all AuxiliaryReturnedTrace

@[expose] public section

/-! Restore the verified incoming algebraic factor on a marked Main
frame and witness each reached child on that same polynomial. -/
noncomputable section
namespace MainReachedFrameNormCm

open BitYSource.Rank (Request)
open MainInternalChildLoop (Outcome ordered orderedEntry)
open MainInternalRequestLoop (Word)
open MainReturnedNormFactors (ValidNorm)
open FifthIncoming (fieldPrimes offsets primeCoprime)
open FifthSourceIncidence (pointSlope)
open FifthPrintedGateWiring (accepts)
open private box_point from MainReachedFrameParityCm

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 4600000

variable {N : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

theorem frame (r : Request N) (marked : Bool) {q : ℕ} (entered : q.Prime) (s : ZMod q)
    (parent : r.params.p=q) (strip : r.s.q=q) (slope : r.s.slope=s.val)
    (hq : r.s.Q ∈ fieldPrimes r.s.M) (hr : r.s.r ∈ offsets r.s.M) (room : 16 ≤ r.s.M*r.s.V)
    (gap : r.params.Y ≤ r.s.V/2)
    (markedRoot : marked=true → FieldIncidences.isRoot r.F q s.val)
    (known : ∀ (v : FieldIncidences.Point) (l : ℕ) (coins tail : List Bool) (W : Word),
      l.Prime → r.params.base < l → FieldIncidences.isRoot r.F l (pointSlope l v).val →
      r.params.child l (pointSlope l v) coins = some (.row W,tail) → ∀ a ∈ W, ValidNorm r.F a)
    {coins tail : List Bool} {W : Word} {raw alg cand : ℕ}
    (hit : BitYSource.Frame.run (r.trial rh grh marked) raw alg cand coins=some (.row W,tail)) :
    ∀ a ∈ W, ValidNorm r.F a := by
  obtain ⟨i,v,rat,algebraic,children,rank,checked,_,accepted,shape,trace⟩ := MainReachedFrameTraceCm.frame r marked raw alg cand hit
  have rawPoint := box_point r entered s hq hr room strip slope rank
  have denominator := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_filter.mp rawPoint).1).2).1
  have incoming (flag : marked = true) : q ∣ FieldIncidences.norm r.F v := by
    let rooted : Fact q.Prime := ⟨entered⟩
    obtain ⟨_,_,_,_,line,nq⟩ := Finset.mem_filter.mp rawPoint
    have coprime : v.2.Coprime q := (entered.coprime_iff_not_dvd.mpr nq).symm
    have same : pointSlope q v=s := by
      have inv : IsUnit (v.2 : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr coprime
      unfold pointSlope
      rw [line,mul_assoc,ZMod.mul_inv_of_unit _ inv,mul_one]
    apply (FieldIncidences.rootAtSlope r.F v coprime).mpr
    change FieldIncidences.isRoot r.F q (pointSlope q v).val
    rw [same]
    exact markedRoot flag
  have fullReport : accepts (max r.params.Y q) (FieldIncidences.norm r.F v)
      (if marked then (q,1)::algebraic else algebraic) := by
    cases active : marked
    · exact AuxiliaryReturnedFactors.acceptsUp (le_max_left _ _) (by simpa [Request.task,BitPrivateInternalInput.norm_eq,active] using accepted)
    · exact AuxiliaryReturnedFactors.prependAccepted entered (incoming active) (by simpa [Request.task,BitPrivateInternalInput.norm_eq,active,strip] using accepted)
  have allChildren : ∀ z ∈ children.flatten, ValidNorm r.F z := by
    apply AuxiliaryReturnedTrace.everyJoined _ trace
    intro l selected w reached z hz
    obtain ⟨bits,left,hit⟩ := reached
    obtain ⟨above,_,e,mem⟩ := orderedEntry selected
    obtain ⟨prime,small,epos⟩ := accepted.2.1 (l,e) mem
    have divisor : l ∣ (r.task marked v).b := accepted.2.2 ▸ MainTopChildWitness.entryDivides mem epos
    have whole : l ∣ FieldIncidences.norm r.F v := by
      cases active : marked
      · simpa [Request.task,BitPrivateInternalInput.norm_eq,active] using divisor
      · have localDiv : l ∣ FieldIncidences.norm r.F v/q := by simpa [Request.task,BitPrivateInternalInput.norm_eq,active,strip] using divisor
        exact localDiv.trans (Nat.div_dvd_of_dvd (incoming active))
    let qPrime : Fact l.Prime := ⟨prime⟩
    have coprime : v.2.Coprime l := (primeCoprime prime checked.1 (small.trans_lt (gap.trans_lt denominator))).symm
    have root := (FieldIncidences.rootAtSlope r.F v coprime).mp whole
    exact known v l bits left w prime above root hit z hz
  rw [parent] at shape
  subst W
  intro a ha
  rcases List.mem_cons.mp ha with same | old
  · subst a
    exact ⟨checked.2,checked.1.pos,_,fullReport⟩
  · exact allChildren a old

end MainReachedFrameNormCm

#print axioms MainReachedFrameNormCm.frame
