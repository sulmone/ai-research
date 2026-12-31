/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalClockedBoundedCm
public import CofinalWinningClosureCm
public import CofinalWinningWalkCm
public import Batteries.Tactic.OpenPrivate
import all CofinalWinningClosureCm
import all CofinalClockedBoundedCm

@[expose] public section

/-! Charge the winning finite trace against the selected physical clock. -/
noncomputable section
namespace CofinalClockedTransportCm

open BitTape BitXCode Filter Real IntegerInputScales MeasureTheory
open AdaptiveClassDraw (Plan ideal score)
open KalaiClassLaw (Reduced)
open FairStoppedSuffix FairStoppedSuffix.Reader
open private cylinder_subset from CofinalWinningClosureCm
open scoped BigOperators

variable {f : ℕ→ℕ→ℕ} (clock : ClockCm f)

set_option maxRecDepth 36000
set_option maxHeartbeats 6600000

def success (C : CofinalClockedBoundedCm.Checked) (N k : ℕ) : Set Stream :=
  {w | ((C.batch clock).out N k w).isSome = true}

theorem accepts (C : CofinalClockedBoundedCm.Checked) (N k : ℕ) (w : Stream)
    {out : Store (BoundedBatchCm.Internal C.raw) Cell} {used : List Bool} {work : ℕ}
    (ran : Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux (CofinalClockedBoundedCm.input clock N k))
      C.raw.done out used work)
    (fits : work≤f k N) (cover : Draw.Covers w 0 used)
    (safe : (C.value out).isSome=true) : w∈success clock C N k := by
  obtain ⟨_,seen⟩ := ReachedCensoredExecCm.reached C.raw.stopped ran fits w cover
  change (if (CofinalClockedBoundedCm.observation clock C N k w).control=C.raw.done then
    C.value (CofinalClockedBoundedCm.observation clock C N k w).tapes else none).isSome=true
  unfold CofinalClockedBoundedCm.observation
  rw [seen]
  simpa using safe

def Replay (C : CofinalClockedBoundedCm.Checked) (N k : ℕ) (bits : List Bool) : Prop :=
  ∃ (out : Store (BoundedBatchCm.Internal C.raw) Cell) (used unused : List Bool) (work : ℕ),
    bits=used++unused ∧ work≤f k N ∧ (C.value out).isSome=true ∧
    Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux (CofinalClockedBoundedCm.input clock N k))
      C.raw.done out used work

theorem uniform_wins (C : CofinalClockedBoundedCm.Checked) (N k fuel : ℕ)
    (accept : List Bool→Bool)
    (replay : ∀ x : Fin fuel→Bool,accept (List.ofFn x)=true → Replay clock C N k (List.ofFn x)) :
    uniform fuel (fun bits=>score (accept bits))≤(C.batch clock).engine.chance N k := by
  classical
  let s := (Finset.univ : Finset (Fin fuel→Bool)).filter (fun x=>accept (List.ofFn x)=true)
  have each (x : Fin fuel→Bool) (h : x∈s) : BitZFair.part x⊆success clock C N k := by
    intro w hw
    obtain ⟨out,used,unused,work,bits,deadline,hit,ran⟩ := replay x (Finset.mem_filter.mp h).2
    have covers : Draw.Covers w 0 (List.ofFn x) := (Fair.covers_ofFn w 0 x).2 (by
      have eq : BitZFair.cut fuel w=x := hw
      have drop : Fair.drop 0 w=w := by
        funext i
        simp [Fair.drop]
      rwa [drop])
    rw [bits] at covers
    exact accepts clock C N k w ran deadline (Draw.covers_append.mp covers).1 hit
  have count : (∑ x : Fin fuel→Bool,score (accept (List.ofFn x)))=(s.card:ℝ) := by
    have indicator (x : Fin fuel→Bool) : score (accept (List.ofFn x))=
        if accept (List.ofFn x)=true then (1:ℝ) else 0 := by
      cases accept (List.ofFn x) <;> rfl
    simp only [indicator,s,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  change _≤BitZFair.law.real (success clock C N k)
  rw [←BitZFair.sum_uniform,count,mul_comm]
  exact cylinder_subset s _ each

theorem certain (C : CofinalClockedBoundedCm.Checked) (N k : ℕ) (replay : Replay clock C N k []) :
    1≤(C.batch clock).engine.chance N k := by
  have paid := uniform_wins clock C N k 0 (fun _=>true) (fun x _=>by
    have empty : List.ofFn x=[] := List.length_eq_zero_iff.mp (by simp)
    simpa only [empty] using replay)
  simpa [uniform,score] using paid

theorem physical (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N → 3≤KalaiOuterAcceptance.scale N →
      ∀ (clock : ClockCm f) (C : CofinalClockedBoundedCm.Checked) (k raw minFuel : ℕ) (tree : Plan (Reduced N) (raw+1)),
        (∀ fuel, minFuel≤fuel → ∀ x : Fin fuel→Bool,
          (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N) tree (List.ofFn x)).1=true →
            Replay clock C N k (List.ofFn x)) →
        (3/4:ℝ)*ideal tree≤(C.batch clock).engine.chance N k := by
  filter_upwards [NumericPrivateClassLawCm.retention rh grh] with N retained
  intro odd large selectedClock C k raw minFuel tree replay
  obtain ⟨bound,mass⟩ := retained odd large raw tree
  let fuel := max bound minFuel
  exact (mass fuel (le_max_left _ _)).trans
    (uniform_wins selectedClock C N k fuel _ (replay fuel (le_max_right _ _)))

theorem of_walk {C : CofinalClockedBoundedCm.Checked} {N k raw : ℕ}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {plan : Plan (Reduced N) (raw+1)}
    {ports : CofinalWinningWalkCm.Ports (BoundedBatchCm.Internal C.raw) C.raw.PC (Reduced N)}
    {out : Store (BoundedBatchCm.Internal C.raw) Cell} {bits used tail : List Bool} {work : ℕ}
    (walk : CofinalWinningWalkCm.Winning C.raw.rule (NumericPrivateDrawCm.cursor rh grh raw N) ports plan
      (C.raw.start,Block.fill C.raw.Aux (CofinalClockedBoundedCm.input clock N k))
      bits (C.raw.done,out) used tail work)
    (deadline : work ≤ f k N) (returned : (C.value out).isSome=true) :
    Replay clock C N k bits :=
  ⟨out,used,tail,work,walk.exact.2.1,deadline,returned,walk.exact.2.2⟩

end CofinalClockedTransportCm

#print axioms CofinalClockedTransportCm.physical
