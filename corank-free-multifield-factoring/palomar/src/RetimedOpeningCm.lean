module

public import BitTapeOpeningStart
public import BitTapeClockCm
public import BitYScale
import all BitTapeOpeningStart
import all BitYScale

@[expose] public section

/-! Reuse the original opening sampler at the new budget. OpenBoot
takes both packed budget words as data. The opening reader therefore
uses its original chronological bit law under the Coppersmith panel. -/
noncomputable section
namespace RetimedOpeningCm

open BitTape
open BitPublicAttempt (Ready)
open MainInternalChildLoop (Outcome)
open BitTape.PreHit

def block := Opening.start

def price (k N : ℕ) :=
  OpenBoot.price N k (BitYCutoffCm.f k N) + 1 + Opening.cost k N

theorem setup_run {N k : ℕ} [NeZero N] (ready : Ready k N) {w tail : List Bool}
    {outcome : Outcome N (Opening.record k N)} (hit : Main.setup ready w = some (outcome, tail)) :
    ∃ used, w = used ++ tail ∧ used.length ≤ Opening.limit k N ∧
      Main.setup ready used = some (outcome, []) ∧
      block.Exec
        (Compact.source N (BitTapeClockCm.packedIndex k N) (BitYCutoffCm.f k N))
        (Opening.stage N (BitTapeClockCm.packedIndex k N) (BitYCutoffCm.f k N)
          (SmallDivisor.out (Opening.divisor outcome)) used)
        used (price k N) := by
  obtain ⟨used, split, bounded, trace, run⟩ := Opening.consumed ready hit
  refine ⟨used, split, bounded, trace, ?_⟩
  exact (OpenBoot.exec N k (BitYCutoffCm.f k N) (BitYCutoffCm.f k N)).draw.seq (run _ _)

open BitYFeasible BitXCode BitYParameters in
/-- The auxiliary coefficient noise is Brown's exact printed width,
and its binary value has a polynomial-time clock. -/
theorem printed_width_fast :
    Num input width (fun q : Query => AuxiliaryPrintedScales.noise q.N) :=
  (BitYSeed.auxScaleCost BitYParameters.size).eq
    (fun q => BitNumericalSetupCursor.auxScale_eq q.N)

end RetimedOpeningCm

#print axioms RetimedOpeningCm.setup_run
#print axioms RetimedOpeningCm.printed_width_fast
