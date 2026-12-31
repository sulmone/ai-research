/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQueueExecCm
public import WideErasureUseCm
public import BitTapePackSurvey
import all BitTapePackSurvey
import all OrderedPhysicalPeelCm

public section

/-! Export exactly the row replies of the reached wide queue. The
certificate retains the whole stamped reply and the rule is taken
from that same tree. Failed replies and factors emit neither. -/
noncomputable section
namespace WideReachedQueueArchiveCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open TreeIO (width tape)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open OrderedPhysicalPeelCm (Rule ruleTree)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (ReachedTag record)
open scoped Classical

set_option maxRecDepth 23000
set_option maxHeartbeats 7500000

inductive Form
  | cert
  | rule
  deriving DecidableEq

structure Item (N : ℕ) where
  occurrence : ℕ
  ordinal : ℕ
  prime : ℕ
  reply : Outcome N Word

variable {N : ℕ}

@[expose] def Item.raw (x : Item N) := WideAuxSignedCm.output x.occurrence x.ordinal x.prime x.reply

@[expose] def Item.cert (x : Item N) : Option Certificate :=
  match x.reply with
  | .row _ => some (x.prime,x.raw)
  | _ => none

@[expose] def Item.rule (x : Item N) : Option (Rule StampedAtom) :=
  match x.reply with
  | .row w => some (WideAuxSignedCm.rule x.occurrence x.ordinal x.prime w)
  | _ => none

@[expose] def Item.projection (x : Item N) : Form→T
  | .cert => record (x.prime,x.raw)
  | .rule => x.raw.right.left

@[expose] def Item.emit (x : Item N) (kind : Form) : List Cell :=
  match x.reply with
  | .row _ => segment (x.projection kind)
  | _ => []

@[expose] def Item.room (x : Item N) (kind : Form) := width x.raw+width (x.projection kind)+3

@[expose] def items (occurrence : ℕ) : ℕ→List ℕ→List (Outcome N Word)→List (Item N)
  | i,p::ps,o::os => ⟨occurrence,i,p,o⟩::items occurrence (i+1) ps os
  | _,_,_ => []

@[expose] def certificates (xs : List (Item N)) := xs.filterMap Item.cert

@[expose] def rules (xs : List (Item N)) := xs.filterMap Item.rule

theorem raw_items (occurrence i : ℕ) (ps : List ℕ) (outs : List (Outcome N Word)) :
    (items occurrence i ps outs).map Item.raw=WideReachedQueueExecCm.replies occurrence i ps outs := by
  induction ps generalizing i outs with
  | nil => rfl
  | cons p ps ih =>
    cases outs with
    | nil => rfl
    | cons o os => simp only [items,WideReachedQueueExecCm.replies,List.map_cons,Item.raw,ih]

theorem emit_certificates (xs : List (Item N)) :
    xs.flatMap (fun x=>x.emit .cert)=PrivateCompletionDictionaryCm.frames (certificates xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Item.emit,Item.projection,certificates,PrivateCompletionDictionaryCm.frames,batch] at ih
    cases hx : x.reply <;>
      simp [Item.emit,Item.projection,certificates,Item.cert,hx,PrivateCompletionDictionaryCm.frames,batch,ih]

theorem emit_rules (xs : List (Item N)) :
    xs.flatMap (fun x=>x.emit .rule)=OrderedPhysicalPeelCm.frames atomTree (rules xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Item.emit,Item.projection,Item.raw,rules,WideAuxSignedCm.output,OrderedPhysicalPeelCm.frames,batch] at ih
    cases hx : x.reply <;>
      simp [Item.emit,Item.projection,Item.raw,rules,Item.rule,hx,WideAuxSignedCm.output,OrderedPhysicalPeelCm.frames,batch,ih]
    rfl

theorem rule_target (xs : List (Item N)) {c : Certificate} (present : c∈certificates xs) :
    ∃ r∈rules xs,r.1=.prime c.1 := by
  obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp present
  cases h : x.reply with
  | failed => simp [Item.cert,h] at eq
  | factor d proper => simp [Item.cert,h] at eq
  | row w =>
    have cEq : (x.prime,x.raw)=c := Option.some.inj (by simpa only [Item.cert,h] using eq)
    refine ⟨WideAuxSignedCm.rule x.occurrence x.ordinal x.prime w,?_,?_⟩
    · exact List.mem_filterMap.mpr ⟨x,hx,by simp only [Item.rule,h]⟩
    · simp only [WideAuxSignedCm.rule,←cEq]

@[expose] def Valid (xs : List (Item N)) (p : ℕ) (t : T) : Prop := (p,t)∈certificates xs

@[expose] def reachedTags (xs : List (Item N)) : List (ReachedTag (Valid xs)) :=
  (certificates xs).attach.map (fun x=>⟨x.1.1,x.1.2,x.2⟩)

theorem reached_records (xs : List (Item N)) :
    PrivateCompletionDictionaryCm.records (reachedTags xs)=certificates xs := by
  rw [PrivateCompletionDictionaryCm.records,reachedTags,List.map_map]
  change ((certificates xs).attach.map Subtype.val)=_
  simpa only [id_eq,List.map_id] using (List.attach_map_val (f:=id) (l:=certificates xs))

private def projectCode : Form→T
  | .cert => T.arg.fst.fst.fst.snd.fst.mk T.arg.fst
  | .rule => T.arg.fst.snd.fst

private theorem project (kind : Form) :
    Fast (fun x : Item N=>T.pair x.raw .nil) (fun x=>x.room kind) (fun x=>x.projection kind) := by
  refine ⟨projectCode kind,fun _=>20,Small.const 20,?_⟩
  intro a outer
  let E := T.pair (T.pair a.raw .nil) outer
  have x : Within .arg E (.pair a.raw .nil) 2 := .arg
  cases kind with
  | cert =>
    have key : Within T.arg.fst.fst.fst.snd.fst E (num a.prime) 7 := x.left.left.left.right.left
    change Within (projectCode .cert) E (a.projection .cert) 20
    exact (key.mk x.left).mono (by decide)
  | rule =>
    change Within (projectCode .rule) E (a.projection .rule) 20
    exact x.left.right.fst.mono (by decide)

theorem emitter (kind : Form) :
    Emits (fun x : Item N=>x.raw) (fun _=>T.nil) (fun x=>x.room kind)
      (fun x=>x.emit kind) (fun _=>T.nil) := by
  let s := fun x : Item N=>x.room kind
  have p := Survey.segment_fast (project (N:=N) kind)
    (Small.scale.mono (fun x=>by unfold Item.room; omega))
  obtain ⟨code,bound,small,run⟩ := p
  have selected : Fast (fun x : Item N=>T.pair x.raw .nil) s (fun x=>Walk.cells (x.emit kind)) := by
    refine ⟨.branch T.arg.fst.snd (.literal .nil) code,fun x=>bound x+12,small.add (.const 12),?_⟩
    intro a outer
    let E := T.pair (T.pair a.raw .nil) outer
    have x : Within .arg E (.pair a.raw .nil) 2 := .arg
    cases hx : a.reply with
    | failed =>
      have no : Within T.arg.fst.snd E T.nil 4 := by
        simpa only [Item.raw,WideAuxSignedCm.output,hx] using x.left.right
      have h := no.no (b:=code) (Within.literal (y:=T.nil))
      simpa only [Item.emit,hx,Walk.cells] using h.mono (by omega : _≤bound a+12)
    | factor d proper =>
      have no : Within T.arg.fst.snd E T.nil 4 := by
        simpa only [Item.raw,WideAuxSignedCm.output,hx] using x.left.right
      have h := no.no (b:=code) (Within.literal (y:=T.nil))
      simpa only [Item.emit,hx,Walk.cells] using h.mono (by omega : _≤bound a+12)
    | row w =>
      have yes : Within T.arg.fst.snd E
          (.pair (ruleTree atomTree (WideAuxSignedCm.rule a.occurrence a.ordinal a.prime w)) .nil) 4 := by
        simpa only [Item.raw,WideAuxSignedCm.output,hx] using x.left.right
      have h := yes.yes (a:=.literal .nil) (run a outer)
      simpa only [Item.emit,hx] using h.mono (by omega : _≤bound a+12)
  exact selected.pair (.const .nil)

@[expose] def program (N : ℕ) (kind : Form) := (emitter (N:=N) kind).code

@[expose] def format (N : ℕ) (kind : Form) := Walk.block (program N kind)

theorem format_reached (kind : Form) (xs : List (Item N)) (M : ℕ)
    (fits : ∀x∈xs,x.room kind≤M) :
    ∃ cost,(Walk.block (emitter (N:=N) kind).code).Exec
      (Walk.place (batch Item.raw xs) T.nil [])
      (Walk.place (xs.flatMap fun x=>x.emit kind) T.nil []) cost ∧
      cost=Walk.price (emitter (N:=N) kind).code ((emitter (N:=N) kind).fee M) xs.length := by
  refine ⟨_,?_,rfl⟩
  apply Walk.Rounds.exec
  induction xs with
  | nil => exact Walk.Rounds.stop T.nil
  | cons x xs ih =>
    have one := fits x List.mem_cons_self
    have relax := ih (fun r hr=>fits r (List.mem_cons_of_mem _ hr))
    have raw : width x.raw≤M := by unfold Item.room at one; omega
    have base : width T.nil≤M := by
      rw [TreeIO.nil_width]
      unfold Item.room at one
      omega
    have w : (x.emit kind).length≤M := by
      unfold Item.room at one
      unfold Item.emit
      split
      · simp only [Packing.segment,List.length_append,TreeIO.tape_len,List.length_singleton]; omega
      · simp
    have step := (emitter (N:=N) kind).step x one raw base base w
    exact Walk.Rounds.step step relax

end WideReachedQueueArchiveCm

#print axioms WideReachedQueueArchiveCm.rule_target
#print axioms WideReachedQueueArchiveCm.format_reached
