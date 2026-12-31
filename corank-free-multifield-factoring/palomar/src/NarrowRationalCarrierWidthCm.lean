/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowUniformCarrierWidthCm
public import NarrowGroupedStripGenerateCm

@[expose] public section

/-! The accepted marked quotient bounds the literal factor report.
Clipping retains this width proof for precisely the rows the grouped
census actually serializes. -/
noncomputable section
namespace NarrowRationalCarrierWidthCm

open BitTape BitXCode BitYBackend Filter
open TreeIO (width)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open NarrowGroupedStripRationalSoundCm (CertifiedPaid job)
open NarrowCarrierRankWalkCm (remaining)
open NarrowGroupedStripClipCm (clip)
open NarrowCensusFieldsScreenCm (Carrier)
open NarrowCensusFieldMountCm (entries)
open NarrowUniformCarrierWidthCm (metadata_width)

set_option autoImplicit false
set_option maxRecDepth 34500
set_option maxHeartbeats 5900000

variable {N : ℕ}

def room (N limit : ℕ) :=
  4*Trial.Sample.maxBits limit+BandCandidateCm.jobWidth N limit+Trial.fs (Request.pointCap true limit)+10

theorem factors {R : Request N} {bulk : Bool} {i limit : ℕ} (rat : Report)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (sized : R.sized limit) (rank : i.size ≤ BitYSource.Rank.width R.s)
    (accepted : BandScreenCm.result (job R bulk i).quotient rat=BandCandidateArchiveCm.reply true rat) :
    BitYSparse.FactorRoom (Request.pointCap true limit) rat.factors := by
  have confirmed := (BitPrivatePointInput.accept_test rh grh _ _ _).mp
    (NarrowGroupedStripRationalSoundCm.accepted R bulk i rat accepted)
  have value := (R.point_width true sized i rank).a
  change (BandCandidateCm.rational R.s.Q R.s.r (R.job i).v).size ≤ _ at value
  have divide : (job R bulk i).quotient.cofactor ≤ BandCandidateCm.rational R.s.Q R.s.r (R.job i).v :=
    Nat.div_le_self _ _
  have size := (Nat.size_le_size divide).trans value
  refine ⟨fun a seen=>⟨(confirmed.2.1 a seen).1,(confirmed.2.1 a seen).2.2⟩,?_⟩
  rw [confirmed.2.2]
  exact Nat.size_le.mp size

theorem carrier_width {entry ctx : T} {R : Request N} {bulk : Bool} {field i limit : ℕ}
    (rat : Report) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (rank : i.size ≤ BitYSource.Rank.width R.s)
    (accepted : BandScreenCm.result (job R bulk i).quotient rat=BandCandidateArchiveCm.reply true rat) :
    width (ReachedBandCarrierScreenCm.archive i (BandCandidateCm.metadata bulk field R i) rat) ≤ room N limit := by
  have rankSize := rank.trans (Trial.Sample.width_le ready.2.2.1)
  have ordinal := Genus.width_num i
  have label := metadata_width bulk ready rank
  have report := Trial.factors_size (factors rat rh grh ready.2.2.1 rank accepted)
  rw [←Trial.factors] at report
  unfold ReachedBandCarrierScreenCm.archive BandRationalCarrierCm.carrier ScreenReport.output room
  simp only [TreeIO.pair_width,TreeIO.nil_width]
  omega

theorem clipped {R : Request N} {bulk : Bool} {field i cap : ℕ} {answers : List (Option (T×T))}
    (actual : CertifiedPaid R bulk field i answers) : CertifiedPaid R bulk field i (clip cap answers) := by
  induction actual generalizing cap with
  | done i=>exact .done i
  | miss _ ih=>cases cap with
    | zero=>exact .miss (ih (cap:=0))
    | succ cap=>exact .miss (ih (cap:=cap+1))
  | hit rat rank live valid accepted next ih=>cases cap with
    | zero=>exact .miss (ih (cap:=0))
    | succ cap=>exact .hit rat rank live valid accepted (ih (cap:=cap))

theorem entries_width {entry ctx : T} {R : Request N} {bulk : Bool} {field i limit : ℕ}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit) {answers : List (Option (T×T))}
    (reports : CertifiedPaid R bulk field i answers) : ∀ y∈entries i answers,width y ≤ room N limit := by
  induction reports with
  | done i=>intro y member; cases member
  | miss more ih=>simpa only [entries,Option.map_none,Option.toList_none,List.append_nil] using ih
  | @hit i rest rat rank live valid accepted tail ih=>
    intro y member
    simp only [entries,Option.map_some,Option.toList_some,List.mem_append,List.mem_singleton] at member
    rcases member with earlier|rfl
    · exact ih y earlier
    · exact carrier_width rat rh grh ready rank accepted

theorem reached_carriers {entry ctx : T} {R : Request N} {bulk : Bool} {field limit cap : ℕ}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit) {answers : List (Option (T×T))}
    (reports : CertifiedPaid R bulk field 0 answers)
    (carriers : List (Carrier R)) (actual : carriers.map Carrier.tree=entries 0 (clip cap answers)) :
    ∀ r∈carriers,width r.tree ≤ room N limit := by
  intro r found
  have reached : r.tree∈entries 0 (clip cap answers) := actual ▸ List.mem_map_of_mem found
  exact entries_width rh grh ready (clipped (cap:=cap) reports) _ reached

end NarrowRationalCarrierWidthCm

#print axioms NarrowRationalCarrierWidthCm.factors
#print axioms NarrowRationalCarrierWidthCm.reached_carriers
