/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowRationalCapCm
public import NarrowCarrierRankWalkCm

@[expose] public section

/-! Charge each accepted rank to one distinct point of the paid
smooth rational carrier. Padded rank entries contribute nothing. -/
noncomputable section
namespace NarrowCensusRankCountCm

open BitTape BitXCode Finset FifthIncoming
open BitYSource.Rank (Request)
open BitYPublic.Floor.Rank (chosen decoded)
open scoped Classical

set_option maxRecDepth 29600
set_option maxHeartbeats 4950000

def ranks (i : ℕ) : List (Option (T×T)) → List ℕ
  | [] => []
  | o::os => if o.isSome then i::ranks (i+1) os else ranks (i+1) os

theorem lower (i : ℕ) (rs : List (Option (T×T))) :
    ∀ k∈ranks i rs,i≤k := by
  induction rs generalizing i with
  | nil => simp [ranks]
  | cons r rs ih =>
    intro k mem
    cases r with
    | none =>
      exact (Nat.le_succ i).trans (ih (i+1) k (by simpa [ranks] using mem))
    | some _ =>
      have found : k=i ∨ k∈ranks (i+1) rs := by simpa [ranks] using mem
      exact found.elim (fun eq=>eq.symm.le) (fun h=>(Nat.le_succ i).trans (ih (i+1) k h))

theorem distinct (i : ℕ) (rs : List (Option (T×T))) : (ranks i rs).Nodup := by
  induction rs generalizing i with
  | nil => simp [ranks]
  | cons r rs ih =>
    cases r with
    | none => simpa [ranks] using ih (i+1)
    | some _ =>
      simp only [ranks,Option.isSome_some,ite_true,List.nodup_cons]
      exact ⟨fun h=>Nat.not_succ_le_self i (lower (i+1) rs _ h),ih (i+1)⟩

theorem rank_count (i : ℕ) (rs : List (Option (T×T))) :
    (ranks i rs).length=rs.countP Option.isSome := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp [ranks,ih]

theorem actual_point {N : ℕ} (R : Request N) (s : ZMod R.s.q) {i : ℕ}
    (rep : s.val=R.s.slope) (qp : 0<R.s.q) (hq : R.s.Q∈fieldPrimes R.s.M)
    (hr : R.s.r∈offsets R.s.M)
    (width : PhysicalStripFibres.low R.s.M R.s.V≤PhysicalStripFibres.high R.s.M R.s.V)
    (good : Trial.got R i=true) :
    i<(FifthChildRationalPopulation.rawBox R.s.q R.s.M R.s.V R.s.Q R.s.r s).card ∧
    (R.job i).v=PhysicalStripRank.point R.s.q R.s.M R.s.V R.s.Q R.s.r s.val i := by
  have eq := R.decode_eq i
  rw [←rep, PhysicalStripRank.decode,PhysicalStripRank.fullCount s qp hq hr width] at eq
  change (decoded (R.job i).p).1 = _ at eq
  unfold Trial.got at good
  rw [eq] at good
  split at eq
  · rename_i mem
    refine ⟨mem,?_⟩
    unfold BitYSource.Rank.Job.v chosen
    rw [eq]
    rfl
  · rw [ite_eq_right ‹_›] at good
    simp at good

theorem fits {N p : ℕ} (R : Request N) (s : ZMod R.s.q) (rs : List (Option (T×T)))
    (rep : s.val=R.s.slope) (qp : 0<R.s.q) (pp : 0<p) (hq : R.s.Q∈fieldPrimes R.s.M)
    (hr : R.s.r∈offsets R.s.M)
    (width : PhysicalStripFibres.low R.s.M R.s.V≤PhysicalStripFibres.high R.s.M R.s.V)
    (sound : ∀ i∈ranks 0 rs, Trial.got R i=true ∧
      p∣BandCandidateCm.rational R.s.Q R.s.r (R.job i).v ∧
      SmoothIntervals.smooth R.params.y (BandCandidateCm.rational R.s.Q R.s.r (R.job i).v/p)) :
    rs.countP Option.isSome ≤
      (NarrowRationalAverageCm.carrier (NarrowRationalCapCm.numerators R.params.y R.s.M R.s.V p)
        p R.s.Q R.s.r R.s.V).card := by
  let ix := (ranks 0 rs).toFinset
  let v := fun i=>(R.job i).v
  have card : ix.card = rs.countP Option.isSome := by
    rw [List.toFinset_card_of_nodup (distinct 0 rs),rank_count]
  rw [←card]
  apply card_le_card_of_injOn v
  · intro i h
    obtain ⟨good,divides,smooth⟩ := sound i (List.mem_toFinset.mp h)
    exact NarrowRationalCapCm.survivor pp (BandCandidateCm.occupied R i s rep qp hq hr width good) divides smooth
  · intro i hi j hj eq
    obtain ⟨il,iv⟩ := actual_point R s rep qp hq hr width (sound i (List.mem_toFinset.mp hi)).1
    obtain ⟨jl,jv⟩ := actual_point R s rep qp hq hr width (sound j (List.mem_toFinset.mp hj)).1
    exact PhysicalStripRank.pointInj s qp hq hr width il jl (iv.symm.trans (eq.trans jv))

end NarrowCensusRankCountCm

#print axioms NarrowCensusRankCountCm.fits
