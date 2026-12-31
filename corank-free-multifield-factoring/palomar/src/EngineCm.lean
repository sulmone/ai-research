module

public import BitTapePanel
public import BitTapeEngineHeap
import all BitTapePanel
import all BitTapeEngineHeap

@[expose] public section

noncomputable section

namespace BitTape

/-- Polynomial-time preparation of a packed batch index and its
binary instruction budget. The clock's output fixes the actual gate. -/
structure ClockCm (f : ℕ → ℕ → ℕ) where
  block : Block Pair.Port
  degree : ℕ
  index : ℕ → ℕ → ℕ
  run : ∀ N k : ℕ, 0 < N → block.Exec (Pair.input N k)
    (Pair.output N (index k N) (f k N)) ((N.size + k + 2) ^ degree)
  indexSmall : BitYFeasible.Small BitYParameters.width (fun s => (index s.k s.N).size)
  fuelSmall : BitYFeasible.Small BitYParameters.width (fun s => (f s.k s.N).size)
  positive : ∀ k N, 0 < f k N

/-- A complete batch at the cutoff chosen by the clock. The
single-bit admission gate charges the running time once. -/
structure EngineCm (f : ℕ → ℕ → ℕ) where
  clock : ClockCm f
  block : Draw.Block Compact.Stack
  scale : ℕ → ℕ → ℕ
  small : BitYFeasible.Small BitYParameters.width (fun s => scale s.N s.k)
  out : ℕ → ℕ → Stream → Option ℕ
  coins : ℕ → ℕ → Stream → List Bool
  exec : ∀ N k, 0 < N → ∀ w, block.Exec (Compact.source N (clock.index k N) (f k N))
    (Compact.output N (out N k w)) (coins N k w) (scale N k * 2 ^ (f k N).size)
  reads : ∀ N k, 0 < N → ∀ w, Draw.Covers w 0 (coins N k w)
  safe : ∀ N k, 0 < N → ∀ w d, out N k w = some d → BitXHeap.Safe N d

namespace EngineCm
open BitZFair (law)
open MeasureTheory
variable {f : ℕ → ℕ → ℕ} (P : EngineCm f)

def event (N k : ℕ) : Set Stream := {w | (P.out N k w).isSome = true}
def chance (N k : ℕ) := law.real (P.event N k)

theorem measurable {N : ℕ} (pos : 0 < N) (k : ℕ) : MeasurableSet (P.event N k) := by
  let t := P.scale N k * 2 ^ (f k N).size
  have same : P.event N k = Status.Program.accepts P.block .flag
      (Compact.source N (P.clock.index k N) (f k N)) (2 * t) := by
    ext w
    rw [Status.Program.accepts_iff _ _ (P.exec N k pos w) (P.reads N k pos w) le_rfl]
    change (P.out N k w).isSome = true ↔
      ([Cell.bit (P.out N k w).isSome] : List Cell).head? = some (.bit true)
    simp
  rw [same]
  exact Status.measurable_win _ _ _ _

end EngineCm
end BitTape
