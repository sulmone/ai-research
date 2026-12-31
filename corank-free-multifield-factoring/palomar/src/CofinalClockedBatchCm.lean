/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompiledBatchCm

@[expose] public section

/-! A certified batch uses the exact budgets emitted by its clock. -/
noncomputable section
namespace CofinalClockedBatchCm

open BitTape

/-- A batch body uses the actual packed index and numerical cutoff
produced on tape by the clock. Its final divisor must have been checked. -/
structure Batch (f : ℕ→ℕ→ℕ) (clock : ClockCm f) where
  block : Draw.Block Compact.Stack
  scale : ℕ → ℕ → ℕ
  scaleSmall : BitYFeasible.Small BitYParameters.width (fun q => scale q.N q.k)
  out : ℕ → ℕ → Stream → Option ℕ
  coins : ℕ → ℕ → Stream → List Bool
  paid : ∀ N k, 0 < N → ∀ w,
    block.Exec (Compact.source N (clock.index k N) (f k N))
      (Compact.output N (out N k w)) (coins N k w) (scale N k * f k N)
  coversCoins : ∀ N k, 0 < N → ∀ w, Draw.Covers w 0 (coins N k w)
  sound : ∀ N k, 0 < N → ∀ w d, out N k w = some d → BitXHeap.Safe N d

def Batch.engine {f : ℕ→ℕ→ℕ} {clock : ClockCm f} (B : Batch f clock) : EngineCm f where
  clock := clock
  block := B.block
  scale := B.scale
  small := B.scaleSmall
  out := B.out
  coins := B.coins
  exec N k positive w := by
    exact (B.paid N k positive w).mono
      (Nat.mul_le_mul_left _ (Nat.lt_size_self _).le)
  reads := B.coversCoins
  safe := B.sound


end CofinalClockedBatchCm

#print axioms CofinalClockedBatchCm.Batch.engine
