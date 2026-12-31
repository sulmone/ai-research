/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateWindowCountCm
public import BitTapeScreenReport
public import BitYScreenUpdate
public import BitTapeSuspend
public import BitTapeDFSLoop
public import TenScreenSchedule
import all BitTapeScreenReport
import all BitYScreenUpdate
import all BitTapeSuspend
import all BitTapeDFSLoop

public section

/-! The source screen reads its numerical cutoffs and window quota from
the tape. The callback is Brown's paid composite factor tree, and each
successful visit advances the actual cofactor and factor accumulator. -/
noncomputable section
namespace ConfigurablePrivateScreensCm

open BitTape
open BitXCode (T num smallTree)
open BitYCost (Call Within)
open BitYPrivate (factorsTree reportPair extractPrice)
open MainPrivateScreenReports (State value_append extractPositive natPrime)
open SmallFactorStreamedTrials (Input ret thenRead)
open ScreenReport (Job readGate request gateCost)
open TreeIO (state width)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

structure Window where
  base : ℕ
  target : ℕ
  lower : ℕ
  upper : ℕ
  quota : ℕ

@[expose] def Window.tree (j : Window) : T :=
  .pair (num j.base) (.pair (num j.target) (.pair (num j.lower) (.pair (num j.upper) (num j.quota))))

@[expose] def Window.job (j : Window) (N remaining : ℕ) : Job :=
  ⟨N, N.size, j.base, j.target, N.size, remaining⟩

@[expose] def Window.passed {a : ℕ} (j : Window) (s : State a) : Bool :=
  decide (j.quota ≤ PrivateWindowCountCm.tally j.lower j.upper s.factors)

@[expose] def advance {a : ℕ} (s : State a) (target : ℕ) (report : SmallPart.Tree s.remaining) : State a := by
  let parts := SmallPart.extract target report
  have correct := SmallPart.extractSound target report
  refine ⟨s.factors ++ parts.1, parts.2, ?_, ?_, extractPositive target report⟩
  · intro pe found
    rcases List.mem_append.mp found with old | new
    · exact s.valid pe old
    · exact ⟨natPrime (correct.1 pe new).1, (correct.1 pe new).2.2⟩
  · rw [value_append, Nat.mul_assoc, correct.2, s.product]

@[expose] def scan (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) {a : ℕ} :
    List Window → State a → Input (Option (State a))
  | [], s => ret (if s.remaining = 1 then some s else none)
  | j :: rest, s =>
      thenRead (readGate rh grh true (j.job N s.remaining) s.remaining_pos) fun report =>
        let next := advance s j.target report
        if j.passed next then scan rh grh N rest next else ret none

@[expose] def windowsTree (windows : List Window) : T :=
  windows.foldr (fun j rest => .pair j.tree rest) .nil

@[expose] def packet (N : ℕ) {a : ℕ} (s : State a) (windows : List Window) : T :=
  .pair (num N) (.pair (BitYScreen.stateTree s) (windowsTree windows))

@[expose] def answer {a : ℕ} : Option (State a) → T
  | none => .nil
  | some s => .pair (.bit true) (factorsTree s.factors)

private def prepareBody : T :=
  let x := T.arg
  let j := x.snd.snd.fst
  let n := x.fst
  let size := T.app BitXCode.sizeCode n
  let req := T.mk (.literal (.bit true)) (n.mk (size.mk
    (j.fst.mk (j.snd.fst.mk (size.mk x.snd.fst.snd.fst)))))
  .branch x.snd.snd (.literal (.pair .nil .nil)) (req.mk (.literal (.bit true)))

def prepareCode : T := .pair prepareBody .nil

private def finishBody (x : T) : T :=
  let s := x.snd.fst
  let full := (BitXCode.eqCode.app s.snd.fst).app (.literal (num 1))
  let row := (T.mk (.literal (.bit true)) s.fst).mk (.literal .nil)
  .branch full (.literal (.pair .nil .nil)) row

private def advanceBody : T :=
  let x := T.outer.fst.snd
  let j := x.snd.snd.fst
  let previous := x.snd.fst.fst
  let combined := BitYScreen.appendT previous T.arg.fst
  let next := combined.mk (T.arg.snd.mk (.literal BitYScreen.proofData))
  let test := PrivateWindowCountCm.guard j.snd.snd.fst j.snd.snd.snd.fst
    j.snd.snd.snd.snd combined
  let cont := (x.fst.mk (next.mk x.snd.snd.snd)).mk (.literal (.bit true))
  .branch test (.literal (.pair .nil .nil)) cont

private def commitBody : T :=
  let x := T.arg.snd
  let cut := x.snd.snd.fst.snd.fst
  .branch x.snd.snd (finishBody x) (.app (.lam advanceBody) (BitYScreen.extractT cut T.arg.fst))

def commitCode : T := .pair commitBody .nil

def lap : Draw.Block Pair.Port := Suspend.step prepareCode commitCode ScreenReport.gate

def block : Draw.Block Pair.Port := lap.again .second

private theorem prepare_empty (N : ℕ) {a : ℕ} (s : State a) :
    Call prepareCode (packet N s []) (.pair .nil (.bit false)) 20 := by
  apply Call.body
  exact (Within.arg.right.right.no (Within.literal (y := .pair .nil .nil))).mono (by omega)

private def prepPrice (N : ℕ) : ℕ := 76 * N.size + 200

private theorem prepare_visit (N : ℕ) {a : ℕ} (s : State a) (j : Window) (rest : List Window) :
    Call prepareCode (packet N s (j :: rest))
      (.pair (request true (j.job N s.remaining)) (.bit true)) (prepPrice N) := by
  apply Call.body
  let e := TreeIO.frame prepareBody (packet N s (j :: rest)) .nil
  have x : Within T.arg e (packet N s (j :: rest)) 2 := .arg
  have j' := x.right.right.left
  have n := x.left
  have bits := BitYPre.size_apply n
  have req := (Within.literal (y := T.bit true)).mk (n.mk (bits.mk (j'.left.mk (j'.right.left.mk
    (bits.mk x.right.left.right.left)))))
  exact (x.right.right.yes (req.mk (Within.literal (y := T.bit true)))).mono (by unfold prepPrice; omega)

private theorem commit_empty (N : ℕ) {a : ℕ} (s : State a) :
    Call commitCode (.pair .nil (packet N s []))
      (.pair (answer (if s.remaining = 1 then some s else none)) (.bit false)) 220 := by
  apply Call.body
  let e := TreeIO.frame commitBody (.pair .nil (packet N s [])) .nil
  have x : Within T.arg e (.pair .nil (packet N s [])) 2 := .arg
  have s' := x.right.right.left
  have full := BitYPre.eq_apply s'.right.left (Within.literal (y := num 1))
  have degree : (1 : ℕ).size = 1 := rfl
  rw [degree] at full
  have bound : min s.remaining.size 1 ≤ 1 := min_le_right _ _
  have test : Within _ e (.bit (decide (s.remaining = 1))) 190 := full.mono (by omega)
  by_cases h : s.remaining = 1
  · rw [decide_eq_true h] at test
    rw [ite_eq_left h]
    have accepted := ((Within.literal (y := T.bit true)).mk s'.left).mk (Within.literal (y := T.nil))
    exact (x.right.right.right.no (test.yes accepted)).mono (by decide)
  · rw [decide_eq_false h] at test
    rw [ite_eq_right h]
    exact (x.right.right.right.no (test.no (Within.literal (y := .pair .nil .nil)))).mono (by decide)

private def commitPrice (N : ℕ) (remaining : ℕ) : ℕ :=
  ScreenReport.reads remaining + N.size * PrivateWindowCountCm.stepFee N.size + 160 * N.size + 450

private theorem commit_visit {N a : ℕ} (s : State a) (j : Window) (rest : List Window)
    (fit : a ≤ N) (report : SmallPart.Tree s.remaining) (shape : ScreenReport.shape report) :
    let next := advance s j.target report
    Call commitCode (.pair (smallTree report) (packet N s (j :: rest)))
      (if j.passed next then .pair (packet N next rest) (.bit true) else .pair .nil (.bit false))
      (commitPrice N s.remaining) := by
  intro next
  apply Call.body
  let e := TreeIO.frame commitBody (.pair (smallTree report) (packet N s (j :: rest))) .nil
  let extraction := reportPair j.target report
  let u := TreeIO.frame advanceBody extraction e
  have x : Within T.arg e (.pair (smallTree report) (packet N s (j :: rest))) 2 := .arg
  have extract := BitYScreen.extract_run x.right.right.right.left.right.left x.left
  have old : Within T.outer.fst.snd u (packet N s (j :: rest)) 5 := Within.outer.left.right
  have configured := old.right.right.left
  have current : Within T.arg u extraction 2 := Within.arg
  have combined := BitYScreen.append_run old.right.left.left current.left
  have cap := Nat.size_le_size fit
  have oldSize := (BitYScreen.limits s).2.1.trans cap
  have newSize := (BitYScreen.limits next).2.1.trans cap
  have narrow : BitYScreen.Narrow N.size next.factors :=
    fun pe found => (BitYScreen.factors_width next pe found).trans cap
  have guard := PrivateWindowCountCm.guard_run configured.right.right.left
    configured.right.right.right.left configured.right.right.right.right combined newSize narrow
  have state := combined.mk (current.right.mk (Within.literal (y := BitYScreen.proofData)))
  have cont := (old.left.mk (state.mk old.right.right.right)).mk
    (Within.literal (y := T.bit true))
  have price := ScreenReport.price_extract shape j.target
  have applyBody {v : T} {cost : ℕ} (body : Within advanceBody u v cost) :
      Within commitBody e v (cost + ScreenReport.reads s.remaining + 30) :=
    (x.right.right.right.yes (Within.app Within.lam extract body)).mono (by omega)
  cases ok : j.passed next
  · change decide (j.quota ≤ PrivateWindowCountCm.tally j.lower j.upper
      (s.factors ++ (SmallPart.extract j.target report).1)) = false at ok
    rw [ok] at guard
    exact (applyBody (guard.no Within.literal)).mono (by unfold commitPrice; omega)
  · change decide (j.quota ≤ PrivateWindowCountCm.tally j.lower j.upper
      (s.factors ++ (SmallPart.extract j.target report).1)) = true at ok
    rw [ok] at guard
    exact (applyBody (guard.yes cont)).mono (by unfold commitPrice; omega)

@[expose] def reportPrice (N remaining : ℕ) (j : Window) : ℕ :=
  gateCost ScreenReport.degree true (j.job N remaining)

def finishPrice (N : ℕ) {a : ℕ} (s : State a) : ℕ :=
  Suspend.roundFee prepareCode commitCode (packet N s []) .nil .nil
    (answer (if s.remaining = 1 then some s else none)) false false 20 220 1

def visitPrice (N : ℕ) {a : ℕ} (s : State a) (j : Window) (rest : List Window)
    (report : SmallPart.Tree s.remaining) : ℕ :=
  let next := advance s j.target report
  Suspend.roundFee prepareCode commitCode (packet N s (j :: rest)) (request true (j.job N s.remaining))
    (smallTree report) (if j.passed next then packet N next rest else .nil)
    true (j.passed next) (prepPrice N) (commitPrice N s.remaining) (reportPrice N s.remaining j)

inductive Charged (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) {a : ℕ} :
    List Window → State a → List Bool → Option (State a) → List Bool → ℕ → Prop where
  | finish (s : State a) (coins : List Bool) :
      Charged rh grh N [] s coins (if s.remaining = 1 then some s else none) coins (finishPrice N s + 2)
  | rejected {s : State a} {j : Window} {rest : List Window} {coins tail : List Bool}
      {report : SmallPart.Tree s.remaining}
      (read : readGate rh grh true (j.job N s.remaining) s.remaining_pos coins = some (report, tail))
      (fail : j.passed (advance s j.target report) = false) :
      Charged rh grh N (j :: rest) s coins none tail (visitPrice N s j rest report + 2)
  | next {s : State a} {j : Window} {rest : List Window} {coins middle tail : List Bool}
      {out : Option (State a)} {work : ℕ} {report : SmallPart.Tree s.remaining}
      (read : readGate rh grh true (j.job N s.remaining) s.remaining_pos coins = some (report, middle))
      (pass : j.passed (advance s j.target report) = true)
      (later : Charged rh grh N rest (advance s j.target report) middle out tail work) :
      Charged rh grh N (j :: rest) s coins out tail (visitPrice N s j rest report + 2 + work)

variable {N a : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

theorem charge {windows : List Window} {s : State a} {coins tail : List Bool} {out : Option (State a)}
    (read : scan rh grh N windows s coins = some (out, tail)) :
    ∃ work, Charged rh grh N windows s coins out tail work := by
  induction windows generalizing s coins with
  | nil =>
    simp only [scan, ret, Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    exact ⟨_, .finish s coins⟩
  | cons j rest ih =>
    rw [scan] at read
    unfold thenRead at read
    cases got : readGate rh grh true (j.job N s.remaining) s.remaining_pos coins with
    | none => simp [got] at read
    | some hit =>
      obtain ⟨report, middle⟩ := hit
      rw [got] at read
      cases pass : j.passed (advance s j.target report)
      · simp only [pass, Bool.false_eq_true, ite_false, ret, Option.some.injEq, Prod.mk.injEq] at read
        obtain ⟨rfl, rfl⟩ := read
        exact ⟨_, .rejected got pass⟩
      · simp only [pass, ite_true] at read
        obtain ⟨work, later⟩ := ih read
        exact ⟨_, .next got pass later⟩

theorem Charged.exec {windows : List Window} {s : State a} {coins tail : List Bool}
    {out : Option (State a)} {work : ℕ} (charged : Charged rh grh N windows s coins out tail work)
    (fit : a ≤ N) :
    ∃ used, coins = used ++ tail ∧ block.Exec (state (packet N s windows) true)
      (state (answer out) false) used (work + 1) := by
  have remainingFit (x : State a) : x.remaining ≤ N := (BitYScreen.limits x).2.2.trans fit
  have live : 0 < N.size := Nat.size_pos.mpr ((BitYScreen.limits s).1.trans_le fit)
  have travel : ∃ used, coins = used ++ tail ∧ lap.Travel .second (state (packet N s windows) true)
      (state (answer out) false) used work := by
    induction charged with
    | finish s coins =>
      have done := Suspend.idle ScreenReport.gate (prepare_empty N s) (commit_empty N s)
      exact ⟨[], rfl, done.travel (by nofun)⟩
    | @rejected s j rest coins tail report got fail =>
      obtain ⟨shape, used, suffix, draw⟩ :=
        ScreenReport.gate_spec rh grh true (j.job N s.remaining) live s.remaining_pos (remainingFit s) got
      have commit := commit_visit s j rest fit report shape
      dsimp only at commit
      rw [fail] at commit
      have step : lap.Exec (state (packet N s (j :: rest)) true) (state (answer (a := a) none) false) used
          (visitPrice N s j rest report) := by
        unfold lap visitPrice
        simp only [fail, Bool.false_eq_true, ite_false, answer, reportPrice]
        exact Suspend.go (prepare_visit N s j rest) draw commit
      exact ⟨used, suffix, step.travel (by nofun)⟩
    | @next s j rest coins middle tail out work report got pass later ih =>
      obtain ⟨shape, used, suffix, draw⟩ :=
        ScreenReport.gate_spec rh grh true (j.job N s.remaining) live s.remaining_pos (remainingFit s) got
      have commit := commit_visit s j rest fit report shape
      dsimp only at commit
      rw [pass] at commit
      have step : lap.Exec (state (packet N s (j :: rest)) true)
          (state (packet N (advance s j.target report) rest) true) used (visitPrice N s j rest report) := by
        unfold lap visitPrice
        simp only [pass, ite_true, reportPrice]
        exact Suspend.go (prepare_visit N s j rest) draw commit
      obtain ⟨later, unread, after⟩ := ih
      exact ⟨used ++ later, by rw [suffix, unread, List.append_assoc], (step.travel (by nofun)).trans after⟩
  obtain ⟨used, suffix, result⟩ := travel
  exact ⟨used, suffix, result.exit rfl⟩

/-- Ten mounted numerical screens use the same record controller, the
same paid composite gate, and the exact reached suffix at every visit. -/
theorem ten_exec (windows : Fin 10 → Window) (s : State a) (fit : a ≤ N)
    {coins tail : List Bool} {out : Option (State a)}
    (read : scan rh grh N (List.ofFn windows) s coins = some (out, tail)) :
    ∃ used work, coins = used ++ tail ∧
      block.Exec (state (packet N s (List.ofFn windows)) true) (state (answer out) false) used (work + 1) ∧
      Charged rh grh N (List.ofFn windows) s coins out tail work := by
  obtain ⟨work, charged⟩ := charge read
  obtain ⟨used, suffix, reached⟩ := charged.exec fit
  exact ⟨used, work, suffix, reached, charged⟩

end ConfigurablePrivateScreensCm

#print axioms ConfigurablePrivateScreensCm.ten_exec
