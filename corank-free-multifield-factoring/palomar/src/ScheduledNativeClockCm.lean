/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapeClockCm
public import Batteries.Tactic.OpenPrivate
import all BitTapeClockCm

@[expose] public section

/-! Use the generation to price the native cutoff while retaining the
caller index in the packed binary schedule input. -/
noncomputable section
namespace ScheduledNativeClockCm

open BitTape BitXCode BitYCost BitYFeasible
open BitYParameters (Query input width)
open private heapInput readHeap from BitTapeClockCm

set_option autoImplicit false

def gen (k : ℕ) : ℕ := k.size % (k.size.size+1)

def cutoff (k N : ℕ) : ℕ := BitYCutoffCm.f (gen k) N

def packedIndex (k N : ℕ) : ℕ := BitYBatch.pack k (cutoff k N)

def source (N k : ℕ) : Store Compact.Stack Cell :=
  Compact.source N (packedIndex k N) (cutoff k N)

theorem gen_lt (k : ℕ) : gen k<k.size.size+1 := Nat.mod_lt _ (Nat.succ_pos _)

theorem gen_le (k : ℕ) : gen k≤k.size := Nat.mod_le _ _

theorem cutoff_pos (k N : ℕ) : 0<cutoff k N := BitYCutoffCm.f_pos (gen k) N

section
variable {S : Type} {e : S→T} {w k N : S→ℕ}

theorem gen_fast (key : Num e w k) : Num e w (fun s=>gen (k s)) := by
  let length := key.size
  let modulus := length.size.add (.const 1)
  have remainder := length.sub (modulus.mul (length.div modulus))
  simpa only [gen,Nat.mod_eq_sub_mul_div] using remainder

theorem cutoff_fast (key : Num e w k) (n : Num e w N) (positive : ∀ s,0<N s) :
    Num e w (fun s=>cutoff (k s) (N s)) :=
  BitTapeClockCm.fuel_fast (gen_fast key) (key.width.mono fun s=>gen_le (k s)) n positive

theorem packed_fast (key : Num e w k) (n : Num e w N) (positive : ∀ s,0<N s) :
    Num e w (fun s=>packedIndex (k s) (N s)) :=
  BitYParameters.packed key (cutoff_fast key n positive)

end

private theorem nativeCutoff : Num input width (fun s : Query=>cutoff s.k s.N) :=
  cutoff_fast BitYParameters.index BitYParameters.size Query.pos

private theorem nativeIndex : Num input width (fun s : Query=>packedIndex s.k s.N) :=
  packed_fast BitYParameters.index BitYParameters.size Query.pos

theorem uniform : ∃ (p : T) (d : ℕ), ∀ N k : ℕ, 0<N →
    Within p (BitXCursor.Heap.inputCode N k []) (.pair (num (packedIndex k N)) (num (cutoff k N)))
      ((N.size+k+2)^d) := by
  obtain ⟨p,c,small,run⟩ := Fast.bind id readHeap (nativeIndex.fast.pair nativeCutoff.fast)
  obtain ⟨d,bound⟩ := (small.add (.const 1)).add (.const 2)
  refine ⟨.app (.lam p) .env,d,?_⟩
  intro N k pos
  let s : Query := ⟨N,k,pos⟩
  have visits : c s+1+2≤(N.size+k+2)^d := by
    simpa only [s,BitYParameters.width,id_eq] using bound s
  exact (Within.app Within.lam Within.env (run s (.pair p (heapInput s)))).mono (by omega)

theorem generator_exists : Nonempty {clock : ClockCm cutoff // clock.index = packedIndex} := by
  obtain ⟨p,d,h⟩ := uniform
  obtain ⟨degree,bound⟩ := Pair.price_small (N:=Query.N) (k:=Query.k)
    (a:=fun s=>packedIndex s.k s.N) (b:=fun s=>cutoff s.k s.N)
    BitZClock.digits BitZClock.input_bits (BitZClock.clock_bound p d) nativeIndex.width nativeCutoff.width
  refine ⟨⟨⟨Pair.block p,degree,packedIndex,?_,nativeIndex.width,nativeCutoff.width,cutoff_pos⟩,rfl⟩⟩
  intro N k pos
  exact (Pair.exec (h N k pos)).mono (bound ⟨N,k,pos⟩)

def generator : ClockCm cutoff := (Classical.choice generator_exists).val

theorem generator_index : generator.index=packedIndex := (Classical.choice generator_exists).property

theorem reached (N k : ℕ) (pos : 0<N) :
    generator.block.Exec (Pair.input N k)
      (Pair.output N (BitYBatch.pack k (cutoff k N)) (cutoff k N)) ((N.size+k+2)^generator.degree) := by
  simpa only [generator_index,packedIndex] using generator.run N k pos

end ScheduledNativeClockCm

#print axioms ScheduledNativeClockCm.gen_fast
#print axioms ScheduledNativeClockCm.uniform
#print axioms ScheduledNativeClockCm.reached
