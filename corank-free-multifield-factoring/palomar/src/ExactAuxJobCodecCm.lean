/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExactAuxBandFramesCm
public import ExactAuxAlphabetMountCm
import all RuntimeBandJobFramesCm
import all CompactSourceTemplateCm

public section

/-! Encode auxiliary targets, spans and smoothness thresholds with the
exact κ alphabet. Retain the separate common rational base. -/
noncomputable section
namespace ExactAuxJobCodecCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open ScaleBandJobCm (Spec Coefficient)
open Stage3NumericMountCm (Query)
open CorrectedRuntimeBandQueueCm (Job)
open TreeIO (width)

set_option maxRecDepth 31500
set_option maxHeartbeats 4600000

@[expose] def alphabet (q : Query) (x : Coefficient) :=
  Wave3GExactAuxAlphabet.alphabetWord q.N x.numerator x.denominator

def job (q : Query) (x : Spec) : Job :=
  ⟨alphabet q x.targetLower, alphabet q x.targetUpper,
    ⟨0, ExactAuxDegreeMountCm.height q, alphabet q x.sourceSpan, alphabet q x.bulkSpan,
      alphabet q x.rational, alphabet q x.algebraicLower, alphabet q x.algebraicUpper,
      x.base.cutoff q.N, x.fast⟩⟩

abbrev Input := Query × Spec

@[expose] def input (x : Input) : T := .pair (ExactAuxDegreeMountCm.packet x.1) x.2.tree
def output (x : Input) := RuntimeBandJobFramesCm.Job.tree (job x.1 x.2)
@[expose] def room (x : Input) := width (input x)

private theorem exactNum (N : Num input room (fun x => x.1.N)) (f : Input → Coefficient)
    (source : Fast input room (fun x => (f x).tree)) (space : Small room (fun x => width (f x).tree)) :
    Num input room (fun x => alphabet x.1 (f x)) :=
  ExactAuxAlphabetMountCm.alphabet_fast N (by_width source.left (fitL space))
    (by_width source.right (fitR space))

private theorem standardNum (N : Num input room (fun x => x.1.N)) (f : Input → Coefficient)
    (source : Fast input room (fun x => (f x).tree)) (space : Small room (fun x => width (f x).tree)) :
    Num input room (fun x => (f x).cutoff x.1.N) :=
  ScheduledThresholdCm.fast N (by_width source.left (fitL space)) (by_width source.right (fitR space))
    (fun x => x.1.positive) (fun x => (f x).positive) (fun x => (f x).bounded)

private theorem fast : Fast input room output := by
  have inputCode : Fast input room input := Fast.input
  have space : Small room (fun x => width (input x)) := Small.scale
  have n : Num input room (fun x => x.1.N) := by_width inputCode.left.left (fitL (fitL space))
  have height := inputCode.left.right.right.left
  have spec := inputCode.right
  have specSpace : Small room (fun x => width x.2.tree) := fitR space
  have bounds := spec.left
  have boundsSpace := fitL specSpace
  have rest := spec.right
  have restSpace := fitR specSpace
  have spans := rest.left
  have spansSpace := fitL restSpace
  have cuts := rest.right.left
  have cutsSpace := fitL (fitR restSpace)
  have final := rest.right.right.left
  have finalSpace := fitL (fitR (fitR restSpace))
  have lo := exactNum n (fun x => x.2.targetLower) bounds.left (fitL boundsSpace)
  have hi := exactNum n (fun x => x.2.targetUpper) bounds.right (fitR boundsSpace)
  have source := exactNum n (fun x => x.2.sourceSpan) spans.left (fitL spansSpace)
  have bulk := exactNum n (fun x => x.2.bulkSpan) spans.right (fitR spansSpace)
  have rational := exactNum n (fun x => x.2.rational) cuts.left (fitL cutsSpace)
  have base := standardNum n (fun x => x.2.base) cuts.right (fitR cutsSpace)
  have algLo := exactNum n (fun x => x.2.algebraicLower) final.left (fitL finalSpace)
  have algHi := exactNum n (fun x => x.2.algebraicUpper) final.right (fitR finalSpace)
  exact (lo.fast.pair hi.fast).pair
    (height.pair (source.fast.pair (bulk.fast.pair (rational.fast.pair
      (algLo.fast.pair (algHi.fast.pair (base.fast.pair rest.right.right.right)))))))

def body := BitYSeed.body fast

def charge (W : ℕ) := (W+2)^BitYSeed.exp fast

theorem counted (x : Input) (outer : T) :
    Within body (.pair (input x) outer) (output x) (charge (room x)) :=
  BitYSeed.priced fast x outer

theorem alphabet_exact (q : Query) (x : Coefficient) :
    alphabet q x = AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u
      ((x.numerator:ℝ)/x.denominator) q.N :=
  Wave3GExactAuxAlphabet.exact q.N x.numerator x.denominator q.positive x.positive x.bounded

end ExactAuxJobCodecCm

#print axioms ExactAuxJobCodecCm.counted
#print axioms ExactAuxJobCodecCm.alphabet_exact
