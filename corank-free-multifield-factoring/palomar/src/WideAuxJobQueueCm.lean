/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideAuxJobInputCm
public import Batteries.Tactic.OpenPrivate
public import PrivateRowChronologyCm
import all PrivateRowChronologyCm

public section

/-! Traverse the ordered physical wide keys. Retain every callback
reply and increment its ordinal without altering the resident field. -/
noncomputable section
namespace WideAuxJobQueueCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (state tape width)
open BitTape.Packing.Queue (Reg place invoke callback)
open RelaxedTerminalQueueCm (records)
open WideAuxJobInputCm (context input)
open private transfer transferExec finish from PrivateRowChronologyCm

set_option maxRecDepth 31000
set_option maxHeartbeats 3800000

private def writeLink : Link Bool Reg where
  toSlot | false => some .arg | true => some .rev
  fromSlot | .arg => some false | .rev => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

private def contextLink : Link Pair.Port Reg where
  toSlot | .x => some .ctx | .second => some .flag | _ => none
  fromSlot | .ctx => some .x | .flag => some .second | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

private def append := writeLink.subcall (transfer (some .last))
private def armRule (_ : View Reg Cell) : Reg → Cmd Cell
  | .flag => .push (.bit true)
  | _ => .stay
private def arm := Order.Control.one armRule
private def tick : T := .pair (T.mk ((T.app succCode T.arg.fst).mk T.arg.snd) (.literal (.bit false))) .nil
private def increase := contextLink.subcall (TreeIO.body tick)

def lap (P : Draw.Block Pair.Port) :=
  (((WideAuxJobInputCm.prepare.draw.seq (callback.drawSub P)).seq append.draw).seq arm.draw).seq increase.draw

def block (P : Draw.Block Pair.Port) := (lap P).again .src

private theorem increment (i : ℕ) (field : T) :
    Call tick (context i field) (.pair (context (i+1) field) (.bit false)) (15*i.size+18) := by
  apply Call.body
  let ρ := TreeIO.frame tick.left (context i field) .nil
  have x : Within .arg ρ (context i field) 2 := .arg
  have step := ((BitYPre.succ_apply x.left).mk x.right).mk (Within.literal (y:=.bit false))
  exact step.mono (by omega)

def fee (w i p : ℕ) (field row : T) (paid : ℕ) :=
  WideAuxJobInputCm.fee w i p field + 1 + paid + 1 + (width row+1) + 1 + 1 + 1 +
    TreeIO.bill tick (context i field) (context (i+1) field) false (15*i.size+18)

theorem step (P : Draw.Block Pair.Port) (w i p : ℕ) (ps : List ℕ) (field : T) (log : List Cell)
    {row : T} {coins : List Bool} {paid : ℕ}
    (ran : P.Exec (state (input i p field) true) (state row false) coins paid) :
    (lap P).Exec (place (context i field) (records w (p::ps)) log)
      (place (context (i+1) field) (records w ps) ((Packing.segment row).reverse++log))
      coins (fee w i p field row paid) := by
  let ctx := context i field
  let rest := records w ps
  let result := (Packing.segment row).reverse++log
  have a := WideAuxJobInputCm.load w i p ps field log
  have next := callback.drawRun ran (m:=invoke ctx rest log (input i p field) true)
    (s:=invoke ctx rest log row false)
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl)
    (by intro j h; cases j <;> first | rfl | cases h)
  have appended := transferExec (some .last) (tape row) log
  have eq : finish (some .last) ((tape row).reverse++log) = result := by
    simp only [result, finish, Option.elim, Packing.segment, List.reverse_append, List.reverse_singleton, List.nil_append, List.cons_append]
  rw [eq, TreeIO.tape_len] at appended
  have wrote := writeLink.subrun appended (m:=invoke ctx rest log row false) (s:=place ctx rest result)
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl)
    (by intro j h; cases j <;> first | rfl | cases h)
  let armed := BitTape.Packing.Queue.mem rest (tape ctx) [] result [Cell.bit true] [] []
  have attached : arm.Exec (place ctx rest result) armed 1 :=
    Order.Control.exec _ _ _ (by intro j; cases j <;> rfl)
  have ticked := contextLink.subrun (TreeIO.one (increment i field)) (m:=armed)
    (s:=place (context (i+1) field) rest result)
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl)
    (by intro j h; cases j <;> first | rfl | cases h)
  simpa only [lap, fee, List.nil_append, List.append_nil, ctx, append, increase] using
    ((((a.draw.seq next).seq wrote.draw).seq attached.draw).seq ticked.draw)

inductive Trace (P : Draw.Block Pair.Port) (w : ℕ) (field : T) :
    ℕ → List ℕ → List T → Stream → List Bool → ℕ → Prop
  | done (i : ℕ) (fair : Stream) : Trace P w field i [] [] fair [] 0
  | next {i p pending row replies fair used tail cost total}
      (ran : P.Exec (state (input i p field) true) (state row false) used cost)
      (covered : Draw.Covers fair 0 used)
      (rest : Trace P w field (i+1) pending replies (Fair.drop used.length fair) tail total) :
      Trace P w field i (p::pending) (row::replies) fair (used++tail) (fee w i p field row cost+2+total)

theorem reached {P : Draw.Block Pair.Port} {w i : ℕ} {field : T} {pending replies fair coins work}
    (trace : Trace P w field i pending replies fair coins work) (log : List Cell) :
    Draw.Covers fair 0 coins ∧
      (block P).Exec (place (context i field) (records w pending) log)
        (place (context (i+pending.length) field) [] ((batch id replies).reverse++log)) coins (work+1) := by
  suffices h : Draw.Covers fair 0 coins ∧
      (lap P).Travel .src (place (context i field) (records w pending) log)
        (place (context (i+pending.length) field) [] ((batch id replies).reverse++log)) coins work by
    exact ⟨h.1,h.2.exit rfl⟩
  induction trace generalizing log with
  | done i w =>
    simp only [records, List.flatMap_nil, List.length_nil, Nat.add_zero, batch, List.reverse_nil, List.nil_append]
    exact ⟨trivial,Draw.Runs.refl _ _⟩
  | @next i p pending row replies fair used tail cost total ran covered rest ih =>
    have active : place (context i field) (records w (p::pending)) log Reg.src ≠ [] := by
      simp [place, BitTape.Packing.Queue.mem, records, Packing.segment]
    have a := (step P w i p pending field log ran).travel active
    have b := ih ((Packing.segment row).reverse++log)
    have coins : Draw.Covers fair 0 (used++tail) := Draw.covers_append.mpr
      ⟨covered,by simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp b.1⟩
    refine ⟨coins,?_⟩
    simpa only [batch, List.flatMap_cons, id_eq, List.reverse_append, List.append_assoc,
      List.length_cons, Nat.add_comm pending.length 1, Nat.add_assoc] using a.trans b.2

end WideAuxJobQueueCm

#print axioms WideAuxJobQueueCm.reached
