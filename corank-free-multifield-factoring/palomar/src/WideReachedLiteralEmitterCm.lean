/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQueueArchiveCm

@[expose] public section

/-! One literal exporter works at every input integer. Its program
reads the raw reply tree, while typed receipts certify each output. -/
noncomputable section
namespace WideReachedLiteralEmitterCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open TreeIO (width)
open WideReachedQueueArchiveCm (Item Form)

set_option maxRecDepth 25000
set_option maxHeartbeats 4800000

def projection (kind : Form) (raw : T) : T :=
  match kind with
  | .cert => .pair raw.left.left.right.left raw
  | .rule => raw.right.left

def room (kind : Form) (raw : T) := width raw+width (projection kind raw)+3

def emitted (kind : Form) (raw : T) : List Cell :=
  match raw.right with
  | .nil => []
  | .pair _ _ => segment (projection kind raw)

private def projectCode : Form→T
  | .cert => T.arg.fst.fst.fst.snd.fst.mk T.arg.fst
  | .rule => T.arg.fst.snd.fst

private theorem project (kind : Form) :
    Fast (fun x : T=>T.pair x .nil) (room kind) (projection kind) := by
  refine ⟨projectCode kind,fun _=>20,Small.const 20,?_⟩
  intro raw outer
  let E := T.pair (T.pair raw .nil) outer
  have x : Within .arg E (.pair raw .nil) 2 := .arg
  cases kind with
  | cert =>
    have q := x.left.fst.fst.snd.fst
    exact (q.mk x.left).mono (by change _ ≤ (20:ℕ); decide)
  | rule =>
    exact x.left.snd.fst.mono (by change _ ≤ (20:ℕ); decide)

theorem emitter (kind : Form) : Emits id (fun _=>T.nil) (room kind) (emitted kind) (fun _=>T.nil) := by
  obtain ⟨code,cost,small,run⟩ := Survey.segment_fast (project kind)
    (Small.scale.mono (fun x=>by unfold room; omega))
  have chosen : Fast (fun x : T=>T.pair x .nil) (room kind) (fun x=>Walk.cells (emitted kind x)) := by
    refine ⟨.branch T.arg.fst.snd (.literal .nil) code,fun x=>cost x+12,small.add (.const 12),?_⟩
    intro raw outer
    let E := T.pair (T.pair raw .nil) outer
    have x : Within .arg E (.pair raw .nil) 2 := .arg
    have right := x.left.snd
    cases h : raw.right with
    | nil =>
      rw [h] at right
      have no := right.no (b:=code) (Within.literal (y:=T.nil))
      simpa only [emitted,h,Walk.cells] using no.mono (by omega : _≤cost raw+12)
    | pair a b =>
      rw [h] at right
      have yes := right.yes (a:=.literal .nil) (run raw outer)
      simpa only [emitted,h] using yes.mono (by omega : _≤cost raw+12)
  exact chosen.pair (.const .nil)

def program (kind : Form) := (emitter kind).code

def block (kind : Form) := Walk.block (program kind)

def fee (kind : Form) (M n : ℕ) := Walk.price (program kind) ((emitter kind).fee M) n

theorem exact_projection {N : ℕ} (a : Item N) (kind : Form) :
    projection kind a.raw=a.projection kind := by
  cases kind <;> rfl

theorem exact_emit {N : ℕ} (a : Item N) (kind : Form) :
    emitted kind a.raw=a.emit kind := by
  cases h : a.reply with
  | failed => simp [emitted,Item.emit,Item.raw,WideAuxSignedCm.output,h,T.right]
  | factor d proper => simp [emitted,Item.emit,Item.raw,WideAuxSignedCm.output,h,T.right]
  | row w =>
    have keep : a.raw.right=.pair (OrderedPhysicalPeelCm.ruleTree PhysicalSignedPeelingCm.atomTree
        (WideAuxSignedCm.rule a.occurrence a.ordinal a.prime w)) .nil := by
      simp only [Item.raw,WideAuxSignedCm.output,h,T.right]
    rw [emitted,keep,Item.emit,h]
    exact congrArg segment (exact_projection a kind)

theorem format {N : ℕ} (kind : Form) (xs : List (Item N)) (M : ℕ)
    (fit : ∀x∈xs,x.room kind≤M) :
    (block kind).Exec (Walk.place (batch Item.raw xs) T.nil []) (Walk.place (xs.flatMap (fun x=>x.emit kind)) T.nil [])
      (fee kind M xs.length) := by
  apply Walk.Rounds.exec
  induction xs with
  | nil => exact Walk.Rounds.stop T.nil
  | cons x xs ih =>
    have one := fit x List.mem_cons_self
    have rest := ih (fun y hy=>fit y (List.mem_cons_of_mem _ hy))
    have hd : room kind x.raw≤M := by simpa only [room,exact_projection,Item.room] using one
    have raw : width x.raw≤M := by unfold Item.room at one; omega
    have base : width T.nil≤M := by
      rw [TreeIO.nil_width]
      unfold Item.room at one
      omega
    have w : (x.emit kind).length≤M := by
      unfold Item.room at one
      unfold Item.emit
      split
      · simp only [Packing.segment,List.length_append,TreeIO.tape_len,List.length_singleton]
        omega
      · simp
    have printed := (emitter kind).step x.raw hd raw base base
      (show (emitted kind x.raw).length≤M by simpa only [exact_emit] using w)
    rw [exact_emit] at printed
    exact Walk.Rounds.step printed rest

end WideReachedLiteralEmitterCm

#print axioms WideReachedLiteralEmitterCm.format
