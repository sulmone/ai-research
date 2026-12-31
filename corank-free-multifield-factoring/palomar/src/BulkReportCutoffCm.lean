/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMarkedArchiveCm

public section

/-! Reject a marked bulk report if any prime remains above its lower
cutoff. Each comparison uses the actual prime in the stored report. -/
noncomputable section
namespace BulkReportCutoffCm

open BitTape BitXCode BitYCost
open BitYPrivate (factorsTree)
open FifthPrintedGateWiring (accepts)
open BitYPre (le_apply)

set_option maxRecDepth 27500
set_option maxHeartbeats 3800000

@[expose] def bounded (cutoff : ℕ) (fs : SmallPart.Factors) : Bool :=
  fs.all (fun f => decide (f.1 ≤ cutoff))

theorem bounded_iff (cutoff : ℕ) (fs : SmallPart.Factors) :
    bounded cutoff fs = true ↔ ∀ f ∈ fs, f.1 ≤ cutoff := by
  simp [bounded, List.all_eq_true]

@[expose] def fee (cutoff : ℕ) (fs : SmallPart.Factors) : ℕ :=
  fs.length * (100*cutoff.size+150)+10

private def loop : T :=
  let key := T.arg.fst.fst.fst
  let cap := T.arg.snd
  let test := T.app (T.app leCode key) cap
  let go := T.app .self (T.arg.fst.snd.mk cap)
  .branch T.arg.fst (.literal (.bit true)) (.branch test (.literal (.bit false)) go)

def program : T := .pair loop .nil

private theorem computed (cutoff : ℕ) (fs : SmallPart.Factors) (ctx : T) :
    Within loop (TreeIO.frame loop (.pair (factorsTree fs) (num cutoff)) ctx)
      (.bit (bounded cutoff fs)) (fee cutoff fs) := by
  induction fs with
  | nil =>
    exact (Within.arg.left.no Within.literal).mono (by simp [fee])
  | cons f rest ih =>
    let ρ := TreeIO.frame loop (.pair (factorsTree (f::rest)) (num cutoff)) ctx
    have x : Within .arg ρ (.pair (factorsTree (f::rest)) (num cutoff)) 2 := Within.arg
    have key : Within T.arg.fst.fst.fst ρ (num f.1) 5 := x.left.left.left
    have test := le_apply key x.right
    have width := min_le_right f.1.size cutoff.size
    by_cases below : f.1 ≤ cutoff
    · rw [decide_eq_true below] at test
      have next := Within.app Within.self (x.left.right.mk x.right) ih
      simp only [bounded, List.all_cons, decide_eq_true below, Bool.true_and]
      exact (x.left.yes (test.yes next)).mono (by simp only [fee,List.length_cons,Nat.succ_mul]; omega)
    · rw [decide_eq_false below] at test
      simp only [bounded, List.all_cons, decide_eq_false below, Bool.false_and]
      exact (x.left.yes (test.no Within.literal)).mono (by
        simp only [fee,List.length_cons,Nat.succ_mul]
        omega)

theorem counted (cutoff : ℕ) (fs : SmallPart.Factors) :
    Call program (.pair (factorsTree fs) (num cutoff))
      (.bit (bounded cutoff fs)) (fee cutoff fs) :=
  Call.body (computed cutoff fs .nil)

theorem complete {lo q hi value : ℕ} (prime : q.Prime)
    (ordinary : BandArchiveRationalParityCm.Archive) (tag : BandShellRequestsCm.Label)
    (key : tag.prime=q) (full : accepts hi value ordinary.algebraic.factors)
    (hit : ScalarPopulations.hit lo q value) :
    bounded lo (BulkMarkedArchiveCm.marked ordinary tag).algebraic.factors = true := by
  apply (bounded_iff _ _).mpr
  subst q
  exact fun f mem => ((BulkMarkedArchiveCm.exact_report ordinary tag prime full hit).2.1 f mem).2.1

end BulkReportCutoffCm

#print axioms BulkReportCutoffCm.counted
#print axioms BulkReportCutoffCm.complete
