/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalClockedBatchCm
public import BoundedBatchCm
public import Batteries.Tactic.OpenPrivate
import all BoundedBatchCm

public section

/-! Use the existing countdown machine with any certified clock. -/
noncomputable section
namespace CofinalClockedBoundedCm

open BitTape
open BoundedBatchCm (Internal Tape)
open private publicTape stopTape outer expandLink bodyLink wide keepPublic remember expand timeout
  timed_out_exec from BoundedBatchCm

local instance (P : Draw.Block Compact.Stack) : DecidableEq (Tape P) := Classical.decEq _

variable {f : ℕ→ℕ→ℕ} (clock : ClockCm f)

@[expose] def input (N k : ℕ) := Compact.source N (clock.index k N) (f k N)

/-- No time or termination premise: correctness is only required when
the raw body actually reaches its own completed state. -/
structure Checked where
  raw : Draw.Block Compact.Stack
  value : Store (Internal raw) Cell → Option ℕ
  canonical : ∀ N j budget, 0 < N → ∀ s xs a,
    Draw.Runs raw.rule raw.start (Block.fill raw.Aux (Compact.source N j budget)) raw.done s xs a →
      ∀ port, s (.inl port) = Compact.output N (value s) port
  sound : ∀ N j budget, 0 < N → ∀ s xs a,
    Draw.Runs raw.rule raw.start (Block.fill raw.Aux (Compact.source N j budget)) raw.done s xs a →
      ∀ d, value s = some d → BitXHeap.Safe N d

@[expose] def observation (C : Checked) (N k : ℕ) (w : Stream) :=
  CensoredDrawCm.observe C.raw.rule C.raw.done (f k N) C.raw.start
    (Block.fill C.raw.Aux (input clock N k)) w

@[expose] def Checked.out (C : Checked) (N k : ℕ) (w : Stream) : Option ℕ :=
  let seen := observation clock C N k w
  if seen.control = C.raw.done then C.value seen.tapes else none

private def sizes (N k : ℕ) : ℕ :=
  N.size + (clock.index k N).size + (f k N).size

private theorem prepare_exec (P : Draw.Block Compact.Stack) (N k : ℕ) :
    ((remember P).seq (expand P)).Exec
      (wide N 0 false none (Block.fill P.Aux (input clock N k)))
      (wide N (f k N) true none (Block.fill P.Aux (input clock N k)))
      (3 * N.size + 4 + 1 + Expand.price (f k N).size (f k N)) := by
  let raw := Block.fill P.Aux (input clock N k)
  have copied := Block.copy_exec (m := wide N 0 false none raw) (s := wide N 0 true none raw)
    (a := Compact.bin N) (publicTape .x) none (by intro h; cases h)
    rfl rfl rfl (by
      intro i hs
      cases i <;> first | rfl | exact absurd rfl hs)
  rw [Compact.bin_len] at copied
  have unfolded := Expand.exec (Nat.lt_size_self (f k N))
  have loaded := (expandLink P).subrun unfolded
    (m := wide N 0 true none raw) (s := wide N (f k N) true none raw)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      intro i h
      rcases i with (_ | (_ | (_ | i)))
      · rfl
      · cases h
      · rfl
      · rfl)
  exact copied.seq loaded

private theorem cutoff_size (P : Draw.Block Compact.Stack) (N k : ℕ) (i : Internal P) :
    ((Block.fill P.Aux (input clock N k)) i).length ≤ sizes clock N k := by
  cases i with
  | inr _ => simp [Block.fill, sizes]
  | inl port =>
    cases port <;> simp [Block.fill, input, Compact.source, Compact.setup, Compact.bin_len, sizes] <;> omega

private theorem bound_after (C : Checked) (N k : ℕ) (w : Stream) :
    ∀ i, (wide N (observation clock C N k w).remaining true
        (some (decide ((observation clock C N k w).control = C.raw.done)))
        (observation clock C N k w).tapes i).length ≤
      sizes clock N k + 2 * f k N + 2 := by
  let fuel := f k N
  let raw := Block.fill C.raw.Aux (input clock N k)
  intro i
  cases i with
  | none => simp [wide, Compact.bin_len, sizes]; omega
  | some slot =>
    have grew := (CensoredDrawCm.observe_run C.raw.rule C.raw.done fuel C.raw.start raw w).width slot
    change ((CensoredDrawCm.store (observation clock C N k w).remaining
      (some (decide ((observation clock C N k w).control = C.raw.done))) (observation clock C N k w).tapes) slot).length ≤ _
    apply grew.trans
    rcases slot with (_ | (_ | port))
    · simp [CensoredDrawCm.store, Arena.tally, fuel]; omega
    · simp [CensoredDrawCm.store, fuel]; omega
    · have h := cutoff_size clock C.raw N k port
      change (raw port).length + (fuel + 1) ≤ _
      change (raw port).length ≤ sizes clock N k at h
      omega

private theorem observed_exec (C : Checked) (N k : ℕ) (positive : 0 < N) (w : Stream) :
    (BoundedBatchCm.block C.raw).Exec (input clock N k) (Compact.output N (C.out clock N k w)) (observation clock C N k w).coins
      (40 * (sizes clock N k + 1) + 10 * f k N) := by
  let fuel := f k N
  let raw := Block.fill C.raw.Aux (input clock N k)
  let seen := observation clock C N k w
  let mid := wide N seen.remaining true (some (decide (seen.control = C.raw.done))) seen.tapes
  let result := wide (P := C.raw) N 0 false none (Block.fill C.raw.Aux (Compact.output N (C.out clock N k w)))
  have prepare := (prepare_exec clock C.raw N k).draw
  have observe := (bodyLink C.raw).drawInvoke (CensoredDrawCm.stopped C.raw.rule C.raw.done)
    (CensoredDrawCm.observe_run C.raw.rule C.raw.done fuel C.raw.start raw w)
    (m := wide N fuel true none raw) (s := mid) (fun _ => rfl) (fun _ => rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  let room := sizes clock N k + 2 * fuel + 2
  have roomFit : ∀ i, (mid i).length ≤ room := bound_after clock C N k w
  have finish :
      (Draw.Block.choose (fun v => decide (v stopTape = some (.bit true)))
        (Sweep.program keepPublic).draw (timeout C.raw).draw).Exec mid result [] (room + 4 * N.size + 14) := by
    by_cases returned : seen.control = C.raw.done
    · have complete := CensoredDrawCm.observe_raw C.raw.rule C.raw.done fuel C.raw.start raw w
      change Draw.Runs C.raw.rule C.raw.start raw seen.control seen.tapes seen.coins fuel at complete
      rw [returned] at complete
      have canon := C.canonical N (clock.index k N) (f k N) positive _ _ _ complete
      have swept := Sweep.exec keepPublic mid room (fun i _ => roomFit i)
      have equal : Sweep.retain keepPublic mid = result := by
        funext i
        have decoded : C.out clock N k w = C.value seen.tapes := by simp [Checked.out, seen, returned]
        rcases i with (_ | (_ | (_ | (port | aux))))
        · rfl
        · rfl
        · rfl
        · dsimp only [result]
          rw [decoded]
          exact canon port
        · rfl
      rw [equal] at swept
      have pass : decide (peek mid stopTape = some (.bit true)) = true := by
        simp [mid, peek, stopTape, wide, CensoredDrawCm.store, returned]
      exact (Draw.Block.choose_yes (D := (timeout C.raw).draw) pass swept.draw).mono (by omega)
    · have failed : C.out clock N k w = none := by simp [Checked.out, seen, returned]
      have run := timed_out_exec C.raw N seen.remaining room seen.tapes (by
        simpa only [mid, decide_eq_false returned] using roomFit)
      have reject : decide (peek mid stopTape = some (.bit true)) = false := by
        simp [mid, peek, stopTape, wide, CensoredDrawCm.store, returned]
      have stopped : mid = wide N seen.remaining true (some false) seen.tapes := by
        simp only [mid, decide_eq_false returned]
      rw [stopped] at reject ⊢
      have run' := Draw.Block.choose_no (P := (Sweep.program keepPublic).draw)
        (cond := fun v => decide (v stopTape = some (.bit true))) reject run.draw
      dsimp only [result]
      rw [failed]
      exact run'.mono (by omega)
  have work := ((prepare.seq observe).seq finish)
  rw [List.nil_append, List.append_nil] at work
  apply ((outer C.raw).drawRun work (by rintro (_ | (_ | (_ | (_ | _)))) <;> rfl)
    (by rintro (_ | (_ | (_ | (_ | _)))) <;> rfl) (by intro _ impossible; cases impossible)).mono
  unfold room Expand.price
  have h : N.size + (f k N).size ≤ sizes clock N k := by unfold sizes; omega
  omega

def Checked.scale (_C : Checked) (N k : ℕ) : ℕ := 100 * (sizes clock N k + 1)

private theorem scale_small (C : Checked) :
    BitYFeasible.Small BitYParameters.width (fun q => C.scale clock q.N q.k) := by
  exact (BitYFeasible.Small.const 100).mul
    (((BitZClock.digits.add clock.indexSmall).add clock.fuelSmall).add
      (BitYFeasible.Small.const 1))

def Checked.batch (C : Checked) : CofinalClockedBatchCm.Batch f clock where
  block := BoundedBatchCm.block C.raw
  scale := C.scale clock
  scaleSmall := scale_small clock C
  out := C.out clock
  coins N k w := (observation clock C N k w).coins
  paid N k positive w := by
    apply (observed_exec clock C N k positive w).mono
    let fuel := f k N
    let s := sizes clock N k + 1
    change 40 * s + 10 * fuel ≤ (100 * s) * fuel
    have unary := Nat.le_mul_of_pos_right (40 * s) (clock.positive k N)
    have base : 10 ≤ 10 * s := Nat.le_mul_of_pos_right 10 (by dsimp only [s]; omega)
    calc
      40 * s + 10 * fuel ≤ 40 * s * fuel + 10 * s * fuel :=
        Nat.add_le_add unary (Nat.mul_le_mul_right fuel base)
      _ = (50 * s) * fuel := by rw [← Nat.add_mul, ← Nat.add_mul]
      _ ≤ (100 * s) * fuel := Nat.mul_le_mul_right fuel (Nat.mul_le_mul_right s (by decide))
  coversCoins N k _ w :=
    CensoredDrawCm.observe_covers C.raw.rule C.raw.done (f k N) C.raw.start
      (Block.fill C.raw.Aux (input clock N k)) w
  sound N k positive w d accepted := by
    let seen := observation clock C N k w
    change (if seen.control = C.raw.done then C.value seen.tapes else none) = some d at accepted
    by_cases returned : seen.control = C.raw.done
    · have complete := CensoredDrawCm.observe_raw C.raw.rule C.raw.done (f k N) C.raw.start
        (Block.fill C.raw.Aux (input clock N k)) w
      change Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux (input clock N k))
        seen.control seen.tapes seen.coins (f k N) at complete
      rw [returned] at complete
      exact C.sound N (clock.index k N) (f k N) positive _ _ _ complete d (by simpa only [ite_eq_left returned] using accepted)
    · simp only [ite_eq_right returned, reduceCtorEq] at accepted

end CofinalClockedBoundedCm

#print axioms CofinalClockedBoundedCm.Checked.batch
