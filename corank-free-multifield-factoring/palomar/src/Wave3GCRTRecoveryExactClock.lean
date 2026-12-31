/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TimedChronologicalRecoveryCm
public import Batteries.Tactic.OpenPrivate
import all RationalFromSolvedCm
public import ReachedRecoverStageCm

@[expose] public section

noncomputable section

namespace Wave3GCRTRecoveryExactClock

open BitTape
open BitTape.Pick.Scalar (num)
open MainInternalChildLoop (Outcome)
open scoped Classical

set_option maxRecDepth 27000
set_option maxHeartbeats 4600000

open private RationalFromSolvedCm.noOp from RationalFromSolvedCm

/-- Charge the already-solved dispatch, one copy of its resident reply,
the reached signed evaluator, and the physical rational result port. -/
def rationalWork {N : ℕ} (m : Store RationalFromSolvedCm.Base Cell) (evaluate : ℕ)
    (answer : Outcome N (ZMod N)) (tick : ℕ) : ℕ :=
  (1+1+(3*(m SolverItineraryJoinCm.sparseAnswer).length+4+1+evaluate+2))+1+
    (ReachedRationalPortCm.price answer tick+2)

def rationalInput (N : ℕ) (m : Store RationalFromSolvedCm.Base Cell)
    (before : Store SolverSignedJoinCm.SignedTape Cell) : Store ReachedRecoverStageCm.Pub Cell :=
  ReachedRationalPortCm.staged
    (SolverSignedJoinCm.bank m (SelectedItineraryRootsCm.blankReply before)) (Compact.bin N)

def rationalOutput {N : ℕ} (m : Store RationalFromSolvedCm.Base Cell)
    (after : Store SolverSignedJoinCm.SignedTape Cell) (answer : Outcome N (ZMod N)) (tick : ℕ) :
    Store ReachedRecoverStageCm.Pub Cell :=
  ReachedRationalPortCm.published (SolverSignedJoinCm.bank m after)
    (ReachedRationalPortCm.output answer tick)

/-- Keep the exact charge of the literal signed continuation. The
published answer already resides on the recovery input ports. -/
theorem rational_exec {N : ℕ} (m : Store RationalFromSolvedCm.Base Cell)
    {before after : Store SolverSignedJoinCm.SignedTape Cell} {evaluate : ℕ}
    (passed : (m SolverItineraryJoinCm.sparseStatus).head?=some (.bit true))
    (original : before (.inl (some .answer))=m SolverItineraryJoinCm.sparseAnswer)
    (ran : ReachedSignedEvaluatorCm.block.Exec before after evaluate)
    (positive : 0 < N) (answer : Outcome N (ZMod N)) (tick : ℕ)
    (tree : ∀ i,after (.inr (.inl i))=TreeIO.state (ReachedRationalPortCm.report answer tick) true i) :
    RationalFromSolvedCm.block.Exec (rationalInput N m before) (rationalOutput m after answer tick)
      [] (rationalWork m evaluate answer tick) := by
  have idle : RationalFromSolvedCm.noOp.Exec m m [] 1 :=
    (Order.Control.exec _ _ _ (fun _=>rfl)).draw
  have chosen := SolverSignedJoinCm.reached idle passed original ran
  exact ReachedRationalPortCm.joined_exec chosen passed positive answer tick tree

def fieldWork {N : ℕ} [NeZero N] {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (budget w : ℕ) (jobs : List (AlignedItineraryCm.Job N rows reply)) (privateRoot : ZMod N)
    (y : Outcome N (ZMod N)) (scratch : ReachedRecoverStageCm.Scratch) : ℕ :=
  let packets := jobs.reverse.map AlignedItineraryCm.Job.packet
  let got := MultiFieldFactorCm.result budget privateRoot y
  (AlignedItineraryCm.price w jobs+1+(MultiFieldFoldCm.bill budget packets+1+
    MultiFieldFactorCm.finishCost privateRoot y))+2+1+
    CompactFactorReturnCm.price N scratch.index scratch.limit scratch.clock got

/-- The actual row branch uses exactly the reached rational work and the
physical itinerary and Compact-return charges. -/
theorem recover_row {N : ℕ} [NeZero N] {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (w budget : ℕ) (jobs : List (AlignedItineraryCm.Job N rows reply)) (privateRoot a : ZMod N)
    (big : 1 < N) (scratch : ReachedRecoverStageCm.Scratch)
    (m : Store RationalFromSolvedCm.Base Cell)
    {before after : Store SolverSignedJoinCm.SignedTape Cell} {evaluate : ℕ}
    (passed : (m SolverItineraryJoinCm.sparseStatus).head?=some (.bit true))
    (original : before (.inl (some .answer))=m SolverItineraryJoinCm.sparseAnswer)
    (ran : ReachedSignedEvaluatorCm.block.Exec before after evaluate) (tick : ℕ)
    (tree : ∀ i,after (.inr (.inl i))=TreeIO.state (ReachedRationalPortCm.report (.row a) tick) true i)
    (selected : m SolverItineraryJoinCm.sparseAnswer=Validate.binary w reply) :
    let c := ReachedRecoverStageCm.initial N scratch
    let p := rationalInput N m before
    let f := ReachedRecoverStageCm.parked (ReachedRecoverStageCm.fieldInput w jobs privateRoot a)
    let y := MultiFieldFoldCm.outcome budget (jobs.reverse.map AlignedItineraryCm.Job.packet) a
    let got := MultiFieldFactorCm.result budget privateRoot y
    ∃ out, (ReachedRecoverStageCm.afterRational RationalFromSolvedCm.block).Exec
      (ReachedRecoverStageCm.bank c p f) out []
      (rationalWork m evaluate (.row a) tick+1+fieldWork budget w jobs privateRoot y scratch) ∧
      (out (.inl .flag)).head?=some (.bit got.isSome) ∧
      ∀ d, got=some d  →  BitXHeap.Safe N d := by
  intro c p f y got
  let published := rationalOutput m after (.row a) tick
  have formed := rational_exec m passed original ran (by omega : 0 < N) (.row a) tick tree
  have replyPort : published ReachedRecoverStageCm.replyPort=Validate.binary w reply := selected
  have valuePort : published ReachedRecoverStageCm.rationalPort=num N.size a.val := rfl
  have tagPort : published ReachedRationalPortCm.tagSlot=Compact.bin 1 := by
    simpa only [published,rationalOutput,ReachedRationalPortCm.tagNumber] using
      ReachedRationalPortCm.published_tag (SolverSignedJoinCm.bank m after) (.row a) tick
  obtain ⟨carry,work,safe⟩ :=
    ReachedRecoverStageCm.row_exec w budget jobs privateRoot a big scratch published replyPort valuePort tagPort
  refine ⟨_, ReachedRecoverStageCm.afterRational_exec formed work, rfl, safe⟩

/-- Feed a reached chronological trace to the literal countdown with the
actual residual fuel, obtained by subtracting the measured prefix cost
from the scheduled cutoff. -/
theorem reached_after_prefix {N k prior work : ℕ} {initial output : Store TimedChronologicalRecoveryCm.Tape Cell}
    {coins : List Bool}
    (ran : ChronologicalRecoveryCm.block.Exec initial output coins work)
    (total : prior+work ≤ BitYCutoffCm.f k N) (stream : Stream)
    (covered : Draw.Covers stream 0 coins) :
    TimedChronologicalRecoveryCm.failure (BitYCutoffCm.f k N-prior) initial stream =
      (if (output TimedChronologicalRecoveryCm.factor).head?=some (.bit true) then none
       else if (output TimedChronologicalRecoveryCm.status).head?=some (.bit true) then
         some BatchStageTraceCm.Phase.reconstruction else some .sparse) :=
  TimedChronologicalRecoveryCm.reached ran (by omega) stream covered

end Wave3GCRTRecoveryExactClock

#print axioms Wave3GCRTRecoveryExactClock.rational_exec
#print axioms Wave3GCRTRecoveryExactClock.recover_row
#print axioms Wave3GCRTRecoveryExactClock.reached_after_prefix
