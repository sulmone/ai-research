/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GFixedPrefix
public import BitYFamilyRate
public import CoppersmithConstants
import all BitYFamilyRate

@[expose] public section

noncomputable section

namespace Wave3GProbeVisitRate

open Filter BitTape BitXCode BitYBackend
open NativeInitializedField
open RoughReachedSetupData (ProbeNumbers numbers)
open scoped Topology

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

/-- The quadratic positional-lookup term in the family evaluator has
no factorial. It fits the same exponent as the linear sum of local draws
when the slot rate is below the local callback rate. -/
theorem full_price_rate {X : ℕ → Type} {η β : ℝ} {m L B H : Cost X}
    (slots : Rate η m) (lookup : Rate β L) (callback : Rate β B)
    (source : Rate β H) (fits : η≤β) :
    Rate (η+β) (fun N x => BitYFamily.fullPrice N (m N x) (L N x) (B N x) (H N x)) := by
  have cn (n : ℕ) := Rate.c (X:=X) n
  have cb (n : ℕ) := (cn n).widen callback.sign
  have total : β≤η+β := le_add_of_nonneg_left slots.sign
  have cs (n : ℕ) := (cb n).widen total
  have word : Rate 0 (fun N (_ : X N) => (N.size+2)^BitYSeed.exp BitYFamily.widthFast) :=
    (Rate.bits.add (cn 2)).pow _
  have draws : Rate β (fun N x => BitYFamily.drawsPrice N (L N x) (B N x)) :=
    ((((cn 4).left lookup).add (word.widen callback.sign)).add callback).add (cb 250)
  have access : Rate β (fun N x => BitYProbeCount.access (m N x)) :=
    (slots.right (((cn 15).left slots.size).add (cn 30))).widen fits
  have inside := (((((cb (1+15)).add draws).add access).add (((cn 100).left slots.size).widen callback.sign)).add
    (((cn 100).left source.size).widen callback.sign)).add (cb 1100)
  have seq := (slots.mul inside).add (cs 20)
  have last := ((((cb 1).add draws).widen total).add seq).add
    ((((cn 100).left source.size).add ((cn 64).left slots.size)).widen (add_nonneg slots.sign callback.sign))
  simpa only [BitYFamily.fullPrice,BitYFamily.price,BitYProbeCount.seqCost,Nat.add_assoc] using ((last.add (cs 700)).add (cs 60))

/-- Uniform local callback and reader-visit caps for any fixed upper
degree bound below three times the chosen factorial rate. -/
theorem local_caps (C p D q : ℕ) {δ β : ℝ} (pos : 0<δ) (small : δ<2) (room : δ/3<β) :
    ∃ B H : ℕ → ℕ,
      Rate (X:=fun _=>Unit) β (fun N _=>B N) ∧
      Rate (X:=fun _=>Unit) β (fun N _=>H N) ∧
      ∀ {N n : ℕ} (P : Proposal N n) (w A : ℕ) (F : FieldIncidences.Form (n+2))
        (a : ProbeNumbers), A≤C*(N.size+1)^p → 64≤N.size → 2*(n+2)≤N.size →
        n+2≤ActualFieldDegree.degree δ N →
        (∀ i,(P.form i).natAbs≤N) → w≤2^(2*N.size) → F=P.form → a=numbers P w →
        BitYProbeCount.fieldPrice N n A F a 220 (D*(N.size+1)^q)≤B N ∧
        BitProbePaidCursor.fieldCap A N F a≤H N := by
  obtain ⟨V,r,fees⟩ := BitYProbeCount.price_poly C p 220 D q
  obtain ⟨Z,s,source⟩ := BitYProbe.field_poly C p
  have bp : 0≤β := (div_pos pos (by norm_num)).le.trans room.le
  refine ⟨fun N => V*(N.size+1)^r*(ActualFieldDegree.degree δ N).factorial,
    fun N => Z*(N.size+1)^s*(ActualFieldDegree.degree δ N).factorial,
    ⟨bp,?_⟩,⟨bp,?_⟩,?_⟩
  · intro ε ep
    exact (BitYProbe.factorial_poly pos small (room.trans (lt_add_of_pos_right _ ep)) V r).mono (fun _ h _ => h)
  · intro ε ep
    exact (BitYProbe.factorial_poly pos small (room.trans (lt_add_of_pos_right _ ep)) Z s).mono (fun _ h _ => h)
  · intro N n P w A F a addr large deg dmax coeff wide same metaEq
    have factorial := Nat.factorial_le dmax
    exact ⟨(fees P w A F a addr large deg coeff wide same metaEq).trans (Nat.mul_le_mul_left _ factorial),
      (source P w A F a addr large deg coeff wide same metaEq).trans (Nat.mul_le_mul_left _ factorial)⟩

/-- With a fixed prefix, the Coppersmith probe stage fits a rate of
1.86 when the header, reply and resident projections fit their stated
uniform bounds. -/
theorem probe_clock_rate {X : ℕ → Type} (program : T) {head : ∀ N, X N→T}
    {m L B H W : Cost X} (slots : Rate (13/100) m)
    (lookup : Rate (49/100) L) (callback : Rate (49/100) B)
    (source : Rate (49/100) H)
    (headerWidth : Rate (62/100) (fun N x=>TreeIO.width (head N x)))
    (replyWidth : Rate (62/100) W) :
    let c := fun N x => BitYFamily.fullPrice N (m N x) (L N x) (B N x) (H N x)+110
    Rate (186/100) (fun N x=>
      Wave3GFixedPrefix.work program (head N x) (c N x) (10*c N x+1) (W N x)) := by
  intro c
  have base := full_price_rate slots lookup callback source (by norm_num)
  rw [show (13/100:ℝ)+49/100=62/100 by norm_num] at base
  have visit : Rate (62/100) c :=
    base.add ((Rate.c 110).widen (by norm_num))
  have cap := ((Rate.c 10).left visit).add ((Rate.c 1).widen (by norm_num))
  have rate := Wave3GFixedPrefix.work_rate program headerWidth visit cap replyWidth
  rw [show 3*(62/100:ℝ)=186/100 by norm_num] at rate
  exact rate

theorem eta_room : Coppersmith.eta_copp < (13/100:ℝ) := by
  linarith only [Coppersmith.eta_add_a,Coppersmith.a_copp_bounds.1,Coppersmith.b_copp_bounds.2]

theorem kappa_room : Coppersmith.kappa_u < (29/20:ℝ) :=
  Coppersmith.kappa_u_bounds.2.trans (by norm_num)

end Wave3GProbeVisitRate

#print axioms Wave3GProbeVisitRate.full_price_rate
#print axioms Wave3GProbeVisitRate.local_caps
#print axioms Wave3GProbeVisitRate.probe_clock_rate
#print axioms Wave3GProbeVisitRate.eta_room
#print axioms Wave3GProbeVisitRate.kappa_room
