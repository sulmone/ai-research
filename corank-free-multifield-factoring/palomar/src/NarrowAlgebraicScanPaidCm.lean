/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCarrierAlgebraicBillCm
public import NarrowActualCensusChargesCm
public import NarrowGroupedStripAlgebraicTranscriptCm

@[expose] public section

/-! Price each actual algebraic read at its physical screen receipt,
then pass that same work and same consumed bits to the capped sweep. -/
noncomputable section
namespace NarrowAlgebraicScanPaidCm

open BitTape BitXCode
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open NarrowCensusFieldsScreenCm (Carrier Field reply)
open NarrowGroupedStripAlgebraicTranscriptCm (job accepted)
open NarrowActualCensusChargesCm (SweepPaid)

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 6200000

def screenPrice {N : ℕ} {entry : T} {R : Request N} (f : Field entry R) (r : Carrier R) (a : Report) :=
  NarrowReachedCarrierAlgebraicBillCm.price entry f.context r.stamp f.request f.limit f.id r.ordinal r.rational a
    (accepted f r a) (BandScreenCm.price (job f r) a)

def price {N : ℕ} {entry : T} {R : Request N} (f : Field entry R) (r : Carrier R) (a : Report) :=
  NarrowCarrierSweepCm.fee r.tree f.template (reply f r (accepted f r a) a) (screenPrice f r a)+2

inductive Scan {N : ℕ} {entry : T} {R : Request N} (f : Field entry R)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (bound : ℕ) :
    List (Carrier R) → List T → Stream → List Bool → Prop
  | done (w : Stream) : Scan f rh grh bound [] [] w []
  | next {r : Carrier R} {rs : List (Carrier R)} {ys : List T} {a : Report}
      {w : Stream} {used left after : List Bool}
      (read : BitYSource.read rh grh (job f r).fast N (job f r).base (job f r).cutoff
        (job f r).cofactor (used++left)=some (a,left))
      (cover : Draw.Covers w 0 used) (fare : price f r a ≤ bound)
      (tail : Scan f rh grh bound rs ys (Fair.drop used.length w) after) :
      Scan f rh grh bound (r::rs) (reply f r (accepted f r a) a::ys) w (used++after)

theorem project {N : ℕ} {entry : T} {R : Request N} {f : Field entry R}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {bound : ℕ}
    {rs : List (Carrier R)} {ys : List T} {w : Stream} {bits : List Bool}
    (observed : Scan f rh grh bound rs ys w bits) :
    ∃ work,∃ reached : NarrowCarrierSweepCm.Trace (ReachedBandCarrierScreenCm.block entry) f.template
      (rs.map Carrier.tree) ys w bits work,
      SweepPaid (ReachedBandCarrierScreenCm.block entry) f.template bound reached := by
  induction observed with
  | done w=>exact ⟨0,.done w,.done w⟩
  | @next r rs ys a w used left after read covered fare tail ih =>
    have rank : r.ordinal.size ≤ BitYSource.Rank.width f.request.s := f.sameStrip.symm ▸ r.width
    have good := (NarrowCensusFieldsScreenCm.same_rank_test f r.ordinal).trans r.paidPoint
    have actual := NarrowGroupedStripAlgebraicTranscriptCm.screen f r rh grh a read
    have ran := NarrowReachedCarrierAlgebraicBillCm.reached (stamp:=r.stamp) (rat:=r.rational)
      f.ready rank good actual
    obtain ⟨work,rest,paid⟩ := ih
    exact ⟨_, .next ran covered rest, SweepPaid.next (run := ran) (cover := covered) fare paid⟩

end NarrowAlgebraicScanPaidCm

#print axioms NarrowAlgebraicScanPaidCm.project
