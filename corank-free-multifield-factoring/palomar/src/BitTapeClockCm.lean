module

public import EngineCm
public import BitYCutoffCm
public import BitYClockPack
public import BitYClock
import all BitYClockPack
import all BitYClock

@[expose] public section

/-! Use the existing binary arithmetic compiler and physical pair tape
reader to compute the Coppersmith budget on the ordinary panel tapes. -/
noncomputable section
namespace BitTapeClockCm

open BitTape BitXCode BitYCost BitYFeasible
open BitYParameters (Query input width)
open BitYCutoffCm (numerator numerator_le coefficient f)
open FifthWindowCase (timeBits)

variable {S : Type} {w k N : S → ℕ} {e : S → T}

private theorem numerator_fast (precision : Num e w k) (small : Small w k) :
    Num e w (fun s => numerator (k s)) := by
  apply Num.recursion (x := fun _ => numerator) precision small (small.add (.const 2))
      (init := .const 2)
  · intro s i le
    apply Nat.size_le.mpr
    exact (numerator_le i).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  · intro old index previous
    have indexSmall : Small (fun u : Index k => w u.1) (fun u => u.2.val) :=
      (small.pull (fun u : Index k => u.1)).mono fun u => u.2.isLt.le
    let den := (Num.const 2).pow (index.add (.const 1)) (indexSmall.add (.const 1))
    let candidate := ((Num.const 2).mul previous).sub (.const 1)
    let lo := (Num.const 92).mul (den.power 3)
    let hi := (Num.const 27).mul (candidate.power 3)
    let left := (Num.const 8788).mul (den.power 6)
    let right := (hi.sub lo).power 2
    have algorithm := Num.branch lo hi (Num.branch left right candidate (candidate.add (.const 1)))
      (candidate.add (.const 1))
    apply algorithm.eq
    intro u
    simp only [numerator.eq_2, BitYCutoffCm.above]
    split_ifs <;> simp_all

def den (k : ℕ) : ℕ := 83 * 2 ^ (k + 10)

def numBudget (k N : ℕ) : ℕ := 100 * (numerator (k + 10) + 16) * timeBits N

def exponent (k N : ℕ) : ℕ := (numBudget k N + den k - 1) / den k

theorem exponent_eq (k N : ℕ) :
    exponent k N = ⌈coefficient k * (timeBits N : ℚ) / (83 / 100)⌉₊ := by
  unfold exponent
  rw [BitYParameters.rounded _ _ (by unfold den; positivity), BitYCutoffCm.coefficient_value]
  congr 1
  unfold numBudget den
  push_cast
  field_simp

private theorem coefficient_le_three (k : ℕ) : coefficient k ≤ 3 := by
  rw [BitYCutoffCm.coefficient_value, div_le_iff₀ (by positivity)]
  have h := numerator_le (k + 10)
  rw [pow_succ] at h
  have powBound : 16 ≤ (2 : ℕ) ^ (k + 10) := by
    exact le_trans (by decide : 16 ≤ (2 : ℕ) ^ 10)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have room : numerator (k + 10) + 16 ≤ 3 * 2 ^ (k + 10) := by omega
  exact_mod_cast room

private theorem exponent_bound (k N : ℕ) : exponent k N ≤ 4 * timeBits N := by
  rw [exponent_eq, Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℚ) < 83 / 100)]
  push_cast
  have product := mul_le_mul_of_nonneg_right (coefficient_le_three k) (Nat.cast_nonneg (α := ℚ) (timeBits N))
  linarith [Nat.cast_nonneg (α := ℚ) (timeBits N)]

theorem fuel_fast (a : Num e w k) (small : Small w k) (b : Num e w N)
    (positive : ∀ s, 0 < N s) : Num e w (fun s => f (k s) (N s)) := by
  have precision := a.add (.const 10)
  have precisionSmall := small.add (.const 10)
  have approx := (numerator_fast precision precisionSmall).add (.const 16)
  have divisor := (Num.const 83).mul ((Num.const 2).pow precision precisionSmall)
  have time := BitYParameters.time_fast b positive
  have dividend := ((Num.const 100).mul approx).mul time
  have exponents := (((dividend.add divisor).sub (.const 1)).div divisor)
  have bound := ((Small.const 4).mul (BitYParameters.time_small b positive)).mono
    (fun s => exponent_bound (k s) (N s))
  apply ((Num.const 2).pow exponents bound).eq
  intro s
  change 2 ^ exponent (k s) (N s) = _
  rw [exponent_eq]
  rfl

def packedIndex (k N : ℕ) : ℕ := BitYBatch.pack k (f k N)

private theorem budgetNum : Num input width (fun s : Query => f s.k s.N) :=
  fuel_fast BitYParameters.index BitYParameters.index_bound BitYParameters.size Query.pos

private theorem packedNum : Num input width (fun s : Query => packedIndex s.k s.N) :=
  BitYParameters.packed BitYParameters.index budgetNum

private def heapInput (s : Query) := BitXCursor.Heap.inputCode s.N s.k []

private theorem readHeap : Fast heapInput width input := by
  refine ⟨.mk (.fst .arg) (.fst (.snd .arg)), fun _ => 8, Small.const _, ?_⟩
  intro s env
  exact .mk Within.arg.left Within.arg.right.left

theorem uniform : ∃ (p : T) (d : ℕ), ∀ N k : ℕ, 0 < N →
    Within p (BitXCursor.Heap.inputCode N k []) (.pair (num (packedIndex k N)) (num (f k N)))
      ((N.size + k + 2) ^ d) := by
  obtain ⟨p,c,small,run⟩ := Fast.bind id readHeap (packedNum.fast.pair budgetNum.fast)
  obtain ⟨d, bound⟩ := ((small.add (.const 1)).add (.const 2))
  refine ⟨.app (.lam p) .env, d, ?_⟩
  intro N k pos
  let s : Query := ⟨N, k, pos⟩
  have visits : c s + 1 + 2 ≤ (N.size + k + 2) ^ d := by
    simpa only [s, BitYParameters.width, id_eq] using bound s
  exact (Within.app .lam .env (run s (.pair p (heapInput s)))).mono (by omega)

theorem packed_generator_exists : Nonempty {clock : ClockCm f // clock.index = packedIndex} := by
  obtain ⟨p,d,h⟩ := uniform
  obtain ⟨degree, bound⟩ := Pair.price_small (N := Query.N) (k := Query.k)
    (a := fun s => packedIndex s.k s.N) (b := fun s => f s.k s.N)
    BitZClock.digits BitZClock.input_bits (BitZClock.clock_bound p d) packedNum.width budgetNum.width
  refine ⟨⟨⟨Pair.block p, degree, packedIndex, ?_, packedNum.width, budgetNum.width, BitYCutoffCm.f_pos⟩, rfl⟩⟩
  intro N k pos
  exact (Pair.exec (h N k pos)).mono (bound ⟨N, k, pos⟩)

def generator : ClockCm f := (Classical.choice packed_generator_exists).val

theorem generator_index : generator.index = packedIndex :=
  (Classical.choice packed_generator_exists).property

theorem generator_exists : Nonempty (ClockCm f) := ⟨generator⟩

end BitTapeClockCm

#print axioms BitTapeClockCm.fuel_fast
#print axioms BitTapeClockCm.generator_exists
#print axioms BitTapeClockCm.generator_index
