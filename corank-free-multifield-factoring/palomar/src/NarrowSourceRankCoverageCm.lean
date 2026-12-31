/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCensusRankCountCm
public import Wave3GPairSourcePopulation

@[expose] public section

/-! Every analytic source witness occurs at a paid physical ordinal. -/
noncomputable section
namespace NarrowSourceRankCoverageCm

open Finset BitTape BitYSource.Rank
open FifthIncoming
open scoped Classical

set_option maxRecDepth 29000
set_option maxHeartbeats 4800000

theorem raw_source {p y M V Q r : ℕ} (prime : p.Prime)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (unit : IsUnit (Q:ZMod p))
    {v : ℕ×ℕ} (source : v∈FifthOwnRationalPopulation.points y M V p Q r) :
    let s := (r:ZMod p)*(Q:ZMod p)⁻¹
    v∈FifthChildRationalPopulation.rawBox p M V Q r s ∧ v.2.Prime ∧ v.1.Coprime v.2 := by
  intro s
  have h := (FifthOwnRationalPopulation.physical_iff prime.pos hQ hr).mp source
  obtain ⟨aPos,less,primitive,span,k,kp,sm,lo,hi,value⟩ := h
  obtain ⟨den,pb⟩ := mem_filter.mp span
  have cap := (mem_Ioc.mp den).2
  have inBox : v.1∈range V := mem_range.mpr (less.trans_le (cap.trans (by omega)))
  have positive : Q*v.1<r*v.2 := by rw [←value]; exact Nat.lt_add_of_pos_right (Nat.mul_pos prime.pos kp)
  have diff : r*v.2-Q*v.1=p*k := by rw [←value,Nat.add_sub_cancel_left]
  have c := congrArg (fun x : ℕ=>(x:ZMod p)) value
  push_cast at c
  rw [ZMod.natCast_self,zero_mul,add_zero] at c
  have congruent : (v.1:ZMod p)=s*(v.2:ZMod p) := by
    unfold s
    calc
      _ = (Q:ZMod p)⁻¹*((Q:ZMod p)*(v.1:ZMod p)) := by
        rw [←mul_assoc,mul_comm (Q:ZMod p)⁻¹ _,ZMod.mul_inv_of_unit _ unit,one_mul]
      _ = _ := by rw [c]; ring
  have denied : ¬p∣v.2 := by
    intro h
    have be : (v.2:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    have ae : (v.1:ZMod p)=0 := by rw [congruent,be,mul_zero]
    have hd : p∣v.1 := (ZMod.natCast_eq_zero_iff _ _).mp ae
    have both := Nat.dvd_gcd hd h
    change Nat.gcd v.1 v.2=1 at primitive
    rw [primitive] at both
    exact prime.ne_one (Nat.dvd_one.mp both)
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨inBox,den⟩,positive,
    by rwa [diff],by rwa [diff],congruent,denied⟩,pb,primitive⟩

theorem reached {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (R : Request N) (prime : R.s.q.Prime)
    (hQ : R.s.Q∈fieldPrimes R.s.M) (hr : R.s.r∈offsets R.s.M)
    (unit : IsUnit (R.s.Q:ZMod R.s.q))
    (slope : R.s.slope=((R.s.r:ZMod R.s.q)*(R.s.Q:ZMod R.s.q)⁻¹).val)
    (width : PhysicalStripFibres.low R.s.M R.s.V≤PhysicalStripFibres.high R.s.M R.s.V)
    {v : ℕ×ℕ} (source : v∈FifthOwnRationalPopulation.points R.params.y R.s.M R.s.V R.s.q R.s.Q R.s.r) :
    ∃ i<NarrowCarrierRankWalkCm.fuel R.s, (R.job i).v=v ∧ Trial.got R i=true := by
  let _ : NeZero R.s.q := ⟨prime.ne_zero⟩
  let s := (R.s.r:ZMod R.s.q)*(R.s.Q:ZMod R.s.q)⁻¹
  obtain ⟨raw,pb,primitive⟩ := raw_source prime hQ hr unit source
  have code : (R.s.slope:ZMod R.s.q)=s := by
    rw [slope,ZMod.natCast_zmod_val]
  have canonical : R.s.slope<R.s.q := by rw [slope]; exact ZMod.val_lt _
  exact NarrowCarrierRankWalkCm.primitive_rank R rh grh prime.pos canonical hQ hr width
    (by rwa [code]) pb primitive

end NarrowSourceRankCoverageCm

#print axioms NarrowSourceRankCoverageCm.reached
