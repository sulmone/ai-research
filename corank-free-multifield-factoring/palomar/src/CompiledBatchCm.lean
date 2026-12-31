module

public import BitTapeClockCm
public import PanelRetryClosureCm
public import PaperTheorem
import all PaperTheorem

@[expose] public section

/-! Connect a certified direct batch body to the concrete Coppersmith
clock, admission panel, retry node, and Challenge statement. -/
noncomputable section
namespace CompiledBatchCm

open BitTape
open BitGenusDirichletGRHImport
open scoped ENNReal

/-- A batch body uses the actual packed index and numerical cutoff
produced on tape by the clock. Its final divisor must have been checked. -/
structure Batch where
  block : Draw.Block Compact.Stack
  scale : ℕ → ℕ → ℕ
  scaleSmall : BitYFeasible.Small BitYParameters.width (fun q => scale q.N q.k)
  out : ℕ → ℕ → Stream → Option ℕ
  coins : ℕ → ℕ → Stream → List Bool
  paid : ∀ N k, 0 < N → ∀ w,
    block.Exec (Compact.source N (BitTapeClockCm.packedIndex k N) (BitYCutoffCm.f k N))
      (Compact.output N (out N k w)) (coins N k w) (scale N k * BitYCutoffCm.f k N)
  coversCoins : ∀ N k, 0 < N → ∀ w, Draw.Covers w 0 (coins N k w)
  sound : ∀ N k, 0 < N → ∀ w d, out N k w = some d → BitXHeap.Safe N d

def Batch.engine (B : Batch) : EngineCm BitYCutoffCm.f where
  clock := BitTapeClockCm.generator
  block := B.block
  scale := B.scale
  small := B.scaleSmall
  out := B.out
  coins := B.coins
  exec N k positive w := by
    rw [BitTapeClockCm.generator_index]
    exact (B.paid N k positive w).mono
      (Nat.mul_le_mul_left _ (Nat.lt_size_self _).le)
  reads := B.coversCoins
  safe := B.sound

def Batch.splitter (B : Batch) : DFS.Node := NodeCm.block B.engine

private theorem primeTest (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∀ N, NativeLiteralPrimeTest.test N = true ↔ N.Prime := by
  have zeros := PaperTheorem.allCharacters rh grh
  exact NativeLiteralPrimeTest.correct rh (ofDirichletLFunction (PaperTheorem.rightOfHalf zeros) zeros)

theorem Batch.retry_clock (B : Batch) (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∃ d : ℕ, ∀ N, 1 < N → DFS.RunsNode B.splitter N
      (ENNReal.ofReal (((N.size : ℝ) + 2) ^ d / PanelCm.probability B.engine N)) :=
  NodeCm.cost B.engine (primeTest rh grh)

theorem Batch.challenge_of_success (B : Batch) (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH)
    (success : PanelRetryClosureCm.BatchSuccess B.engine) : ChallengeShapeAudit.CoppersmithGoal :=
  PanelRetryClosureCm.challenge_of_batches B.engine (primeTest rh grh) success

end CompiledBatchCm

#print axioms CompiledBatchCm.Batch.retry_clock
#print axioms CompiledBatchCm.Batch.challenge_of_success
