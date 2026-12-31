module

public import CensoredDrawCm
public import CompiledBatchCm
public import BitTapeDrawSweep
import all BitTapeDrawSweep

public section

noncomputable section
namespace BoundedBatchCm

open BitTape

abbrev Internal (P : Draw.Block Compact.Stack) := Compact.Stack ⊕ P.Aux
abbrev Tape (P : Draw.Block Compact.Stack) := Option (CensoredDrawCm.Tape (Internal P))

local instance (P : Draw.Block Compact.Stack) : DecidableEq (Tape P) := Classical.decEq _

@[expose] def input (N k : ℕ) :=
  Compact.source N (BitTapeClockCm.packedIndex k N) (BitYCutoffCm.f k N)

private def publicTape {P : Draw.Block Compact.Stack} (i : Compact.Stack) : Tape P :=
  some (some (some (.inl i)))

private def budgetTape {P : Draw.Block Compact.Stack} : Tape P := some none
private def stopTape {P : Draw.Block Compact.Stack} : Tape P := some (some none)

private def outer (P : Draw.Block Compact.Stack) : Link (Tape P) Compact.Stack where
  toSlot | some (some (some (.inl i))) => some i | _ => none
  fromSlot i := some (publicTape i)
  forward := by
    rintro (_ | (_ | (_ | (_ | _)))) port h <;> cases h; rfl
  backward := by intro port i h; cases h; rfl

private def bodyLink (P : Draw.Block Compact.Stack) : Link (CensoredDrawCm.Tape (Internal P)) (Tape P) where
  toSlot i := some (some i)
  fromSlot := id
  forward := by intro _ _ h; cases h; rfl
  backward := by rintro (_ | i) slot h <;> cases h; rfl

private def expandLink (P : Draw.Block Compact.Stack) : Link Bool (Tape P) where
  toSlot | false => some (publicTape .f) | true => some budgetTape
  fromSlot
    | some none => some true
    | some (some (some (.inl .f))) => some false
    | _ => none
  forward := by intro i _ h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_ | (_ | (_ | (port | aux)))) i h
    · cases h
    · cases h; rfl
    · cases h
    · cases port <;> cases h; rfl
    · cases h

private def flagLink (P : Draw.Block Compact.Stack) : Link Unit (Tape P) where
  toSlot _ := some (publicTape .flag)
  fromSlot | some (some (some (.inl .flag))) => some () | _ => none
  forward := by intro i _ h; cases h; cases i; rfl
  backward := by
    rintro (_ | (_ | (_ | (port | aux)))) i h
    · cases h
    · cases h
    · cases h
    · cases port <;> cases h; rfl
    · cases h

private def wide {P : Draw.Block Compact.Stack} (N fuel : ℕ) (saved : Bool)
    (reported : Option Bool) (raw : Store (Internal P) Cell) : Store (Tape P) Cell
  | none => if saved then Compact.bin N else []
  | some i => CensoredDrawCm.store fuel reported raw i

private def keepPublic {P : Draw.Block Compact.Stack} : Tape P → Bool
  | some (some (some (.inl _))) => true
  | _ => false

private def remember (P : Draw.Block Compact.Stack) :=
  Block.copy (publicTape (P := P) .x) none (by intro h; cases h)

private def expand (P : Draw.Block Compact.Stack) := (expandLink P).subcall Expand.block

private def limited (P : Draw.Block Compact.Stack) :=
  (bodyLink P).drawCall (CensoredDrawCm.rule P.rule P.done) (some P.start) none
    (CensoredDrawCm.stopped P.rule P.done)

private def timeout (P : Draw.Block Compact.Stack) : Block (Tape P) :=
  ((Sweep.program Option.isNone).seq
    (Block.move none (publicTape .x) (by intro h; cases h))).seq
    ((flagLink P).call (Panel.pushRule (.bit false)) false true (Panel.stopped (.bit false)))

/-- Save the input, expand the budget, run the body under a one-tick
countdown, and reclaim all scratch tapes. Expiry restores an ordinary
rejected Compact result. -/
def block (P : Draw.Block Compact.Stack) : Draw.Block Compact.Stack :=
  (outer P).drawSub ((((remember P).seq (expand P)).draw.seq (limited P)).seq
    (Draw.Block.choose (fun v => decide (v stopTape = some (.bit true)))
      (Sweep.program keepPublic).draw (timeout P).draw))

/-- No time or termination premise: correctness is only required when
the raw body actually reaches its own completed state. -/
structure Checked where
  raw : Draw.Block Compact.Stack
  value : Store (Internal raw) Cell → Option ℕ
  canonical : ∀ N k, 0 < N → ∀ s xs a,
    Draw.Runs raw.rule raw.start (Block.fill raw.Aux (input N k)) raw.done s xs a →
      ∀ port, s (.inl port) = Compact.output N (value s) port
  sound : ∀ N k, 0 < N → ∀ s xs a,
    Draw.Runs raw.rule raw.start (Block.fill raw.Aux (input N k)) raw.done s xs a →
      ∀ d, value s = some d → BitXHeap.Safe N d

private def observation (C : Checked) (N k : ℕ) (w : Stream) :=
  CensoredDrawCm.observe C.raw.rule C.raw.done (BitYCutoffCm.f k N) C.raw.start
    (Block.fill C.raw.Aux (input N k)) w

def Checked.out (C : Checked) (N k : ℕ) (w : Stream) : Option ℕ :=
  let seen := observation C N k w
  if seen.control = C.raw.done then C.value seen.tapes else none

private def sizes (N k : ℕ) : ℕ :=
  N.size + (BitTapeClockCm.packedIndex k N).size + (BitYCutoffCm.f k N).size

private theorem prepare_exec (P : Draw.Block Compact.Stack) (N k : ℕ) :
    ((remember P).seq (expand P)).Exec
      (wide N 0 false none (Block.fill P.Aux (input N k)))
      (wide N (BitYCutoffCm.f k N) true none (Block.fill P.Aux (input N k)))
      (3 * N.size + 4 + 1 + Expand.price (BitYCutoffCm.f k N).size (BitYCutoffCm.f k N)) := by
  let raw := Block.fill P.Aux (input N k)
  have copied := Block.copy_exec (m := wide N 0 false none raw) (s := wide N 0 true none raw)
    (a := Compact.bin N) (publicTape .x) none (by intro h; cases h)
    rfl rfl rfl (by
      intro i hs
      cases i <;> first | rfl | exact absurd rfl hs)
  rw [Compact.bin_len] at copied
  have unfolded := Expand.exec (Nat.lt_size_self (BitYCutoffCm.f k N))
  have loaded := (expandLink P).subrun unfolded
    (m := wide N 0 true none raw) (s := wide N (BitYCutoffCm.f k N) true none raw)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      intro i h
      rcases i with (_ | (_ | (_ | i)))
      · rfl
      · cases h
      · rfl
      · rfl)
  exact copied.seq loaded

private theorem timed_out_exec (P : Draw.Block Compact.Stack) (N fuel room : ℕ)
    (raw : Store (Internal P) Cell)
    (bounded : ∀ i, (wide N fuel true (some false) raw i : List Cell).length ≤ room) :
    (timeout P).Exec (wide N fuel true (some false) raw)
      (wide N 0 false none (Block.fill P.Aux (Compact.output N none)))
      (room + 4 * N.size + 12) := by
  let temp : Store (Tape P) Cell := fun i => if i.isNone then Compact.bin N else []
  let clean := wide N 0 false none (Block.fill P.Aux (Compact.source N 0 0))
  have empty := Sweep.exec Option.isNone (wide N fuel true (some false) raw) room
    (fun i _ => bounded i)
  have keep : Sweep.retain Option.isNone (wide N fuel true (some false) raw) = temp := by
    funext i
    cases i <;> rfl
  rw [keep] at empty
  have restore := Block.move_exec (m := temp) (s := clean) (a := Compact.bin N)
    none (publicTape .x) (by intro h; cases h) rfl rfl rfl rfl (by
      intro i hs hx
      rcases i with (_ | (_ | (_ | (port | _))))
      · exact absurd rfl hs
      · rfl
      · rfl
      · cases port <;> first | rfl | exact absurd rfl hx
      · rfl)
  have flagRun : Runs (Panel.pushRule (.bit false)) false (fun _ : Unit => []) true
      (fun _ => [.bit false]) 1 := Runs.one rfl (fun _ => rfl)
  have flag := (flagLink P).invoke (Panel.stopped (.bit false)) flagRun (m := clean)
    (s := wide N 0 false none (Block.fill P.Aux (Compact.output N none)))
    (fun _ => rfl) (fun _ => rfl) (by
      intro i h
      rcases i with (_ | (_ | (_ | (port | _))))
      · rfl
      · rfl
      · rfl
      · cases port <;> first | rfl | cases h
      · rfl)
  rw [Compact.bin_len] at restore
  apply ((empty.seq restore).seq flag).mono
  omega

private theorem cutoff_size (P : Draw.Block Compact.Stack) (N k : ℕ) (i : Internal P) :
    ((Block.fill P.Aux (input N k)) i).length ≤ sizes N k := by
  cases i with
  | inr _ => simp [Block.fill, sizes]
  | inl port =>
    cases port <;> simp [Block.fill, input, Compact.source, Compact.setup, Compact.bin_len, sizes] <;> omega

private theorem bound_after (C : Checked) (N k : ℕ) (w : Stream) :
    ∀ i, (wide N (observation C N k w).remaining true
        (some (decide ((observation C N k w).control = C.raw.done)))
        (observation C N k w).tapes i).length ≤
      sizes N k + 2 * BitYCutoffCm.f k N + 2 := by
  let f := BitYCutoffCm.f k N
  let raw := Block.fill C.raw.Aux (input N k)
  intro i
  cases i with
  | none => simp [wide, Compact.bin_len, sizes]; omega
  | some slot =>
    have grew := (CensoredDrawCm.observe_run C.raw.rule C.raw.done f C.raw.start raw w).width slot
    change ((CensoredDrawCm.store (observation C N k w).remaining
      (some (decide ((observation C N k w).control = C.raw.done))) (observation C N k w).tapes) slot).length ≤ _
    apply grew.trans
    rcases slot with (_ | (_ | port))
    · simp [CensoredDrawCm.store, Arena.tally, f]; omega
    · simp [CensoredDrawCm.store, f]; omega
    · have h := cutoff_size C.raw N k port
      change (raw port).length + (f + 1) ≤ _
      change (raw port).length ≤ sizes N k at h
      omega

private theorem observed_exec (C : Checked) (N k : ℕ) (positive : 0 < N) (w : Stream) :
    (block C.raw).Exec (input N k) (Compact.output N (C.out N k w)) (observation C N k w).coins
      (40 * (sizes N k + 1) + 10 * BitYCutoffCm.f k N) := by
  let f := BitYCutoffCm.f k N
  let raw := Block.fill C.raw.Aux (input N k)
  let seen := observation C N k w
  let mid := wide N seen.remaining true (some (decide (seen.control = C.raw.done))) seen.tapes
  let result := wide (P := C.raw) N 0 false none (Block.fill C.raw.Aux (Compact.output N (C.out N k w)))
  have prepare := (prepare_exec C.raw N k).draw
  have observe := (bodyLink C.raw).drawInvoke (CensoredDrawCm.stopped C.raw.rule C.raw.done)
    (CensoredDrawCm.observe_run C.raw.rule C.raw.done f C.raw.start raw w)
    (m := wide N f true none raw) (s := mid) (fun _ => rfl) (fun _ => rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  let room := sizes N k + 2 * f + 2
  have roomFit : ∀ i, (mid i).length ≤ room := bound_after C N k w
  have finish :
      (Draw.Block.choose (fun v => decide (v stopTape = some (.bit true)))
        (Sweep.program keepPublic).draw (timeout C.raw).draw).Exec mid result [] (room + 4 * N.size + 14) := by
    by_cases returned : seen.control = C.raw.done
    · have complete := CensoredDrawCm.observe_raw C.raw.rule C.raw.done f C.raw.start raw w
      change Draw.Runs C.raw.rule C.raw.start raw seen.control seen.tapes seen.coins f at complete
      rw [returned] at complete
      have canon := C.canonical N k positive _ _ _ complete
      have swept := Sweep.exec keepPublic mid room (fun i _ => roomFit i)
      have equal : Sweep.retain keepPublic mid = result := by
        funext i
        have decoded : C.out N k w = C.value seen.tapes := by simp [Checked.out, seen, returned]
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
    · have failed : C.out N k w = none := by simp [Checked.out, seen, returned]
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
  have h : N.size + (BitYCutoffCm.f k N).size ≤ sizes N k := by unfold sizes; omega
  omega

def Checked.scale (_C : Checked) (N k : ℕ) : ℕ := 100 * (sizes N k + 1)

private theorem scale_small (C : Checked) :
    BitYFeasible.Small BitYParameters.width (fun q => C.scale q.N q.k) := by
  have packed : BitYFeasible.Small BitYParameters.width
      (fun q => (BitTapeClockCm.packedIndex q.k q.N).size) := by
    simpa only [BitTapeClockCm.generator_index] using BitTapeClockCm.generator.indexSmall
  exact (BitYFeasible.Small.const 100).mul
    (((BitZClock.digits.add packed).add BitTapeClockCm.generator.fuelSmall).add
      (BitYFeasible.Small.const 1))

def Checked.batch (C : Checked) : CompiledBatchCm.Batch where
  block := block C.raw
  scale := C.scale
  scaleSmall := scale_small C
  out := C.out
  coins N k w := (observation C N k w).coins
  paid N k positive w := by
    apply (observed_exec C N k positive w).mono
    let f := BitYCutoffCm.f k N
    let s := sizes N k + 1
    change 40 * s + 10 * f ≤ (100 * s) * f
    have unary := Nat.le_mul_of_pos_right (40 * s) (BitYCutoffCm.f_pos k N)
    have base : 10 ≤ 10 * s := Nat.le_mul_of_pos_right 10 (by dsimp only [s]; omega)
    calc
      40 * s + 10 * f ≤ 40 * s * f + 10 * s * f :=
        Nat.add_le_add unary (Nat.mul_le_mul_right f base)
      _ = (50 * s) * f := by rw [← Nat.add_mul, ← Nat.add_mul]
      _ ≤ (100 * s) * f := Nat.mul_le_mul_right f (Nat.mul_le_mul_right s (by decide))
  coversCoins N k _ w :=
    CensoredDrawCm.observe_covers C.raw.rule C.raw.done (BitYCutoffCm.f k N) C.raw.start
      (Block.fill C.raw.Aux (input N k)) w
  sound N k positive w d accepted := by
    let seen := observation C N k w
    change (if seen.control = C.raw.done then C.value seen.tapes else none) = some d at accepted
    by_cases returned : seen.control = C.raw.done
    · have complete := CensoredDrawCm.observe_raw C.raw.rule C.raw.done (BitYCutoffCm.f k N) C.raw.start
        (Block.fill C.raw.Aux (input N k)) w
      change Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux (input N k))
        seen.control seen.tapes seen.coins (BitYCutoffCm.f k N) at complete
      rw [returned] at complete
      exact C.sound N k positive _ _ _ complete d (by simpa only [ite_eq_left returned] using accepted)
    · simp only [ite_eq_right returned, reduceCtorEq] at accepted

end BoundedBatchCm

#print axioms BoundedBatchCm.Checked.batch
