/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedResidentRecipeWireCm

@[expose] public section

/-! Read canonical slot requests on a single resident field family,
then emit their native recovery descriptors in request order. -/
noncomputable section
namespace ResidentRecipeQueueCm

open BitTape BitTape.Packing BitTape.Packing.Walk
open BitXCode BitYCost BitYFeasible
open NativeMixedLedger (Family FieldSlot)
open BitYFamily (slot)
open ReachedResidentRecipeWireCm (Request)

set_option maxRecDepth 35000
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 100000

structure Source (N k : ℕ) (F : Family N k) (resident : T) where
  id : FieldSlot k
  width : ℕ
  read : BitYFlag.Slot F id resident width

variable {N k : ℕ} {F : Family N k} {resident : T}

def message (s : Source N k F resident) := slot s.id
def context (N : ℕ) (f : T) : T := .pair (num N) f
def request (s : Source N k F resident) : Request := ⟨N, ResidentFieldRecipeCm.recipe F s.id⟩
def wire (s : Source N k F resident) := ReachedResidentRecipeWireCm.wire (request s)

def weight (s : Source N k F resident) :=
  ResidentFieldRecipeCm.visits F s.id s.width + ReachedResidentRecipeWireCm.weight (request s) + 30

private def payload : T :=
  let ctx := T.arg.snd
  let input := ctx.fst.mk (ctx.snd.mk T.arg.fst)
  ctx.fst.mk ((T.app (.literal ResidentFieldRecipeCm.program) input).fst)

theorem native (pos : 1<N) :
    Fast (fun s : Source N k F resident=>T.pair (message s) (context N resident)) weight
      (fun s=>ReachedResidentRecipeWireCm.input (request s)) := by
  refine ⟨payload,fun s=>ResidentFieldRecipeCm.visits F s.id s.width+30,
    Small.scale.mono (fun s=>by unfold weight; omega),?_⟩
  intro s ρ
  let e := T.pair (T.pair (message s) (context N resident)) ρ
  have arg : Within T.arg e (.pair (message s) (context N resident)) 2 := .arg
  have input := arg.right.left.mk (arg.right.right.mk arg.left)
  have read := (ResidentFieldRecipeCm.counted pos s.read).run Within.literal input
  change Within payload e (ReachedResidentRecipeWireCm.input ⟨N, ResidentFieldRecipeCm.recipe F s.id⟩)
    (ResidentFieldRecipeCm.visits F s.id s.width+30)
  rw [ReachedResidentRecipeWireCm.shaped F s.id (by omega)]
  exact (arg.right.left.mk read.left).mono (by omega)

theorem encoded (pos : 1<N) :
    Fast (fun s : Source N k F resident=>T.pair (message s) (context N resident)) weight
      (fun s => cells (wire s)) := by
  obtain ⟨p,n,small,ran⟩ := ReachedResidentRecipeWireCm.encoded.fast
  have pulled : Fast (fun s : Source N k F resident=>ReachedResidentRecipeWireCm.input (request s))
      (fun s => ReachedResidentRecipeWireCm.weight (request s)) (fun s => cells (wire s)) :=
    ⟨p,fun s=>n (request s),small.pull request,fun s=>ran (request s)⟩
  have grew := BitYFlag.enlarge pulled
    (Small.scale.mono (w:=weight) (fun s=>by unfold weight; omega))
  exact Fast.bind id (native pos) grew

theorem emitter (pos : 1<N) :
    Emits (message (F:=F) (resident:=resident)) (fun _ => context N resident) weight wire
      (fun _ => context N resident) :=
  (encoded pos).pair (Fast.input.right (x:=message) (y:=fun _=>context N resident))

def block (pos : 1<N) := Walk.block (emitter (F:=F) (resident:=resident) pos).code

theorem reached (pos : 1<N) (jobs : List (Source N k F resident)) (M : ℕ)
    (numerical : ∀ s∈jobs, weight s≤M)
    (fits : ∀ s∈jobs, TreeIO.width (message s)≤M ∧ (wire s).length≤M)
    (ctx : TreeIO.width (context N resident)≤M) :
    (block (F:=F) (resident:=resident) pos).Exec
      (Walk.place (batch message jobs) (context N resident) [])
      (Walk.place (jobs.flatMap wire) (context N resident) [])
      (Walk.price (emitter (F:=F) (resident:=resident) pos).code
        ((emitter (F:=F) (resident:=resident) pos).fee M) jobs.length) := by
  apply Walk.Rounds.exec
  induction jobs with
  | nil => exact .stop _
  | cons j js ih =>
    simp only [batch,List.flatMap_cons,List.length_cons]
    have present : j∈j::js := List.mem_cons_self
    have bounds := fits j present
    have step := (emitter (F:=F) (resident:=resident) pos).step j (numerical j present)
      bounds.1 ctx ctx bounds.2
    exact .step step (ih (fun s mem=>numerical s (List.mem_cons_of_mem _ mem))
      (fun s mem=>fits s (List.mem_cons_of_mem _ mem)))

end ResidentRecipeQueueCm

#print axioms ResidentRecipeQueueCm.reached
