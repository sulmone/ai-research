/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactEvenFactorCm
public import CofinalClockedBatchCm
public import ScheduledNativeClockCm
public import ReachedCensoredExecCm
public import Batteries.Tactic.OpenPrivate
public import BitTapeClockCm
import all BitTapeClockCm
import all CompactEvenFactorCm

public section

/-! Put the validated even-input branch in front of a compiled batch.
Odd inputs use the original batch on the same stream. -/
noncomputable section
namespace ScheduledCompactEvenBatchCm

open BitTape Filter Real IntegerInputScales MeasureTheory
open BitTape.Compact (bin setup output)
open BitYFeasible (Small)
open BitYBackend (Rate)
open ScheduledNativeClockCm (cutoff generator gen cutoff_pos)
open BitXHeap (Safe)
open private exponent_bound from BitTapeClockCm
open scoped Topology Classical

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 4200000

abbrev Batch := CofinalClockedBatchCm.Batch cutoff generator

@[expose] def out (B : Batch) (N k : ℕ) (w : Stream) : Option ℕ :=
  if 2∣N then CompactEvenFactorCm.checked N else B.out N k w

@[expose] def coins (B : Batch) (N k : ℕ) (w : Stream) : List Bool :=
  if 2∣N then [] else B.coins N k w

@[expose] def overhead (N k : ℕ) : ℕ :=
  20*(N.size+1)^2+(generator.index k N).size+(cutoff k N).size+20

theorem overhead_bound (N k : ℕ) :
    CompactEvenFactorCm.price N (bin (generator.index k N)) (bin (cutoff k N))+2≤overhead N k := by
  have bound := BitTape.Verify.Finish.price_le N.size 2
  unfold CompactEvenFactorCm.price overhead
  rw [Compact.bin_len,Compact.bin_len]
  have wider : 12*(N.size+1)^2≤20*(N.size+1)^2 :=
    Nat.mul_le_mul_right _ (by decide)
  omega

private theorem overhead_small :
    Small BitYParameters.width (fun q=>overhead q.N q.k) := by
  have packed : Small BitYParameters.width (fun q=>(generator.index q.k q.N).size) := by
    exact generator.indexSmall
  exact ((((Small.const 20).mul ((BitZClock.digits.add (Small.const 1)).pow 2)).add packed).add
    generator.fuelSmall).add (Small.const 20)

def batch (B : Batch) : Batch where
  block := CompactEvenFactorCm.first B.block
  scale N k := B.scale N k+overhead N k
  scaleSmall := B.scaleSmall.add overhead_small
  out := out B
  coins := coins B
  paid N k positive w := by
    let j := bin (generator.index k N)
    let limit := bin (cutoff k N)
    have budget : 0<cutoff k N := cutoff_pos k N
    change (CompactEvenFactorCm.first B.block).Exec (setup (bin N) j limit [] [] [])
      (output N (out B N k w)) (coins B N k w) ((B.scale N k+overhead N k)*cutoff k N)
    by_cases parity : 2∣N
    · have head := CompactEvenFactorCm.lowEven_eq N positive j limit
      rw [decide_eq_true parity] at head
      simp only [out,coins,ite_eq_left parity]
      have ran := Draw.Block.choose_yes (cond:=CompactEvenFactorCm.lowEven) (D:=B.block)
        head (CompactEvenFactorCm.validated N j limit).draw
      have grow : overhead N k≤(B.scale N k+overhead N k)*cutoff k N :=
        (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ budget)
      exact ran.mono ((overhead_bound N k).trans grow)
    · have ran := CompactEvenFactorCm.odd_run B.block positive parity j limit (B.paid N k positive w)
      simp only [out,coins,ite_eq_right parity]
      have extra : 2≤overhead N k*cutoff k N := by
        have small : 2≤overhead N k := by unfold overhead; omega
        exact small.trans (Nat.le_mul_of_pos_right _ budget)
      exact ran.mono (by rw [Nat.add_mul]; exact Nat.add_le_add_left extra _)
  coversCoins N k positive w := by
    by_cases parity : 2∣N
    · simp only [coins,ite_eq_left parity]
      trivial
    · simpa only [coins,ite_eq_right parity] using B.coversCoins N k positive w
  sound N k positive w d reached := by
    by_cases parity : 2∣N
    · exact CompactEvenFactorCm.checked_safe (by simpa only [out,ite_eq_left parity] using reached)
    · exact B.sound N k positive w d (by simpa only [out,ite_eq_right parity] using reached)

theorem even_out (B : Batch) (N k : ℕ) (w : Stream) (large : 4≤N) (even : 2∣N) :
    (batch B).out N k w=some 2 := by
  simp only [batch,out,ite_eq_left even,CompactEvenFactorCm.checked_even N large even]

theorem even_chance (B : Batch) (N k : ℕ) (large : 4≤N) (even : 2∣N) :
    (batch B).engine.chance N k=1 := by
  have all : (batch B).engine.event N k=Set.univ := by
    ext w
    change ((batch B).out N k w).isSome=true ↔ w∈Set.univ
    rw [even_out B N k w large even]
    simp
  unfold EngineCm.chance
  rw [all,probReal_univ]

theorem odd_chance (B : Batch) (N k : ℕ) (odd : ¬2∣N) :
    (batch B).engine.chance N k=B.engine.chance N k := by
  have same : (batch B).engine.event N k=B.engine.event N k := by
    ext w
    change (out B N k w).isSome=true ↔ (B.out N k w).isSome=true
    rw [out,ite_eq_right odd]
  unfold EngineCm.chance
  rw [same]

theorem composite_floor (B : Batch) (N k : ℕ) (large : 4≤N) {target : ℝ}
    (targetCap : target≤1) (oddBound : ¬2∣N → target≤B.engine.chance N k) :
    target≤(batch B).engine.chance N k := by
  by_cases even : 2∣N
  · rw [even_chance B N k large even]
    exact targetCap
  · rw [odd_chance B N k even]
    exact oddBound even

private theorem fuel_bits (k N : ℕ) : (cutoff k N).size≤4*FifthWindowCase.timeBits N+1 := by
  have eq : cutoff k N=2^BitTapeClockCm.exponent (gen k) N := by
    rw [BitTapeClockCm.exponent_eq]
    rfl
  rw [eq,Nat.size_pow]
  exact Nat.add_le_add_right (exponent_bound (gen k) N) 1

theorem under_cutoff (k : ℕ) : ∀ᶠ N : ℕ in atTop,overhead N k≤cutoff k N := by
  let alpha := (BitYCutoffCm.coefficient (gen k):ℝ)/2
  have ac := half_pos (BitYCutoffCm.coefficient_positive (gen k))
  have ag : alpha < (BitYCutoffCm.coefficient (gen k):ℝ) := half_lt_self (BitYCutoffCm.coefficient_positive (gen k))
  have pay : Rate (X:=fun _=>Unit) 0 (fun N _=>40*(N.size+1)^2+(2*k.size+40)) :=
    ((Rate.c 40).left ((Rate.bits.add (Rate.c 1)).pow 2)).add (Rate.c (2*k.size+40))
  filter_upwards [pay.bound alpha ac,BitYCutoff.lower (BitYCutoffCm.f_pos (gen k)) (BitYCutoffCm.f_limit (gen k)) ag,
    FifthOwnSeparated.coefficientPrices] with N polynomial timer geometry
  have deg : FifthWindowCase.mainDegree N≤N.size := by have q := geometry.2.1; omega
  have index : N.size.size≤N.size := Nat.size_le.mpr (Nat.lt_two_pow_self (n := N.size))
  have time : FifthWindowCase.timeBits N≤N.size^2 := by
    simpa only [FifthWindowCase.timeBits,pow_two] using Nat.mul_le_mul deg index
  have fund : (cutoff k N).size ≤ 4*N.size^2+1 :=
    (fuel_bits k N).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ time) _)
  have overheadCap : overhead N k≤40*(N.size+1)^2+(2*k.size+40) := by
    unfold overhead
    rw [ScheduledNativeClockCm.generator_index,ScheduledNativeClockCm.packedIndex,BitYBatch.size_pack]
    have square : N.size^2 ≤ (N.size+1)^2 := Nat.pow_le_pow_left (Nat.le_succ _) _
    omega
  have paid := polynomial ()
  rw [zero_add] at paid
  exact Nat.cast_le.mp ((Nat.cast_le.mpr overheadCap).trans (paid.trans timer))

theorem reached_before_cutoff (fallback : Draw.Block Compact.Stack) (N k : ℕ)
    (large : 4≤N) (even : 2∣N) (fits : overhead N k≤cutoff k N) (w : Stream) :
    let raw := CompactEvenFactorCm.first fallback
    ∃ left : ℕ, CensoredDrawCm.observe raw.rule raw.done (cutoff k N) raw.start
      (Block.fill raw.Aux (Compact.source N (generator.index k N) (cutoff k N))) w =
      ⟨raw.done,Block.fill raw.Aux (Compact.output N (some 2)),left,[]⟩ := by
  intro raw
  have checked := (CompactEvenFactorCm.even_run fallback N (bin (generator.index k N)) (bin (cutoff k N)) large even).1
  have time := (overhead_bound N k).trans fits
  exact ReachedCensoredExecCm.reached raw.stopped checked time w trivial

end ScheduledCompactEvenBatchCm

#print axioms ScheduledCompactEvenBatchCm.even_chance
#print axioms ScheduledCompactEvenBatchCm.odd_chance
#print axioms ScheduledCompactEvenBatchCm.reached_before_cutoff
