/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedResidentRecipeWireCm
public import BitTapePreHitMainLoaderData
public import BitTapeOrderFieldInit
import all BitTapePreHitMainLoaderData
import all BitTapeOrderFieldInit

public section

/-! A reached recipe descriptor loads with the stock direct-register
reader. The output keeps the real unread recipe suffix. -/
noncomputable section
namespace ResidentRecipeReadCm

open BitTape BitTape.Order
open BitTape.PreHit.Main.Loader (Reg bank extract)
open ReachedResidentRecipeWireCm (Request wire)

set_option maxRecDepth 26000
set_option maxHeartbeats 2900000

@[expose] def input (q : Request) (suffix rows : List Cell) :=
  bank (wire q++suffix) [] rows [] [] [] [] []

@[expose] def output (q : Request) (suffix rows : List Cell) :=
  bank suffix (bits (Pick.Content.nat.put q.r.field)) rows (Height.nat q.N)
    (Evaluate.enc q.r.root) (Stream.word q.r.modulus) (Add.term q.r.ownLeading) []

theorem head (q : Request) (suffix rows : List Cell) :
    extract.Exec (input q suffix rows) (output q suffix rows) ((wire q).length+4) := by
  apply BitTape.PreHit.Main.Loader.load
  exact ⟨by simp [bits],by simp [Height.nat,Stream.term_eq,bits],
    by simpa only [Evaluate.enc] using (show Cell.sep∉Height.nat q.r.root.val by
      simp [Height.nat,Stream.term_eq,bits]),Stream.no_sep _,by simp [Stream.term_eq,bits]⟩

abbrev Tape := Reg ⊕ Lift.Slot

@[expose] def configPort (i : Lift.Slot) : Tape :=
  if i=0 then .inl .modulus else if i=1 then .inl .arg else if i=2 then .inl .low
  else if i=6 then .inl .lead else .inr i

@[expose] def configSource (i : Lift.Slot) (s : Store Tape Cell) := s (configPort i)

private def decodeLink : Link Reg Tape where
  toSlot p := some (.inl p)
  fromSlot | .inl p => some p | _ => none
  forward := by intro _ _ h; cases h; rfl
  backward := by rintro (_|_) _ h; cases h; rfl; cases h

private def configLink : Link Lift.Slot Tape where
  toSlot p := some (configPort p)
  fromSlot
    | .inl .modulus => some 0
    | .inl .arg => some 1
    | .inl .low => some 2
    | .inl .lead => some 6
    | .inr p => if p=0 ∨ p=1 ∨ p=2 ∨ p=6 then none else some p
    | _ => none
  forward := by
    intro i p h
    cases h
    fin_cases i <;> rfl
  backward := by
    rintro (r|p) i h
    · cases r <;> cases h <;> rfl
    · fin_cases p <;> cases h <;> rfl

@[expose] def start (q : Request) (suffix rows : List Cell) : Store Tape Cell :=
  Sum.elim (input q suffix rows) fun _=>[]

@[expose] def cfg (q : Request) := q.r.config

@[expose] def ready (q : Request) (suffix rows : List Cell) : Store Tape Cell :=
  Sum.elim (output q suffix rows)
    (fun i=>if i=0 ∨ i=1 ∨ i=2 ∨ i=6 then [] else cfg q i)

def block := (decodeLink.subcall extract).seq (configLink.subcall Field.init)

theorem configuration (q : Request) (suffix rows : List Cell) (i : Lift.Slot) :
    configSource i (ready q suffix rows)=cfg q i := by
  by_cases h : i=0 ∨ i=1 ∨ i=2 ∨ i=6
  · rcases h with rfl|rfl|rfl|rfl <;> rfl
  · push Not at h
    simp [configSource,configPort,ready,h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem mounted (q : Request) (suffix rows : List Cell) :
    block.Exec (start q suffix rows) (ready q suffix rows)
      ((wire q).length+4+1+Field.initPrice q.r.modulus q.r.ownLeading) := by
  let parsed : Store Tape Cell := Sum.elim (output q suffix rows) fun _=>[]
  have read := decodeLink.subrun (head q suffix rows) (m:=start q suffix rows) (s:=parsed)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h; cases h; rfl)
  have init := configLink.subrun (Field.init_exec q.r.modulus q.r.ownLeading q.r.root [] q.r.positive)
    (m:=parsed) (s:=ready q suffix rows)
    (by
      intro i
      change Field.input q.r.modulus q.r.ownLeading q.r.root [] i=configSource i parsed
      by_cases h : i=0 ∨ i=1 ∨ i=2 ∨ i=6
      · rcases h with rfl|rfl|rfl|rfl <;> rfl
      · push Not at h
        simp [configSource,configPort,parsed,Field.input,Lift.put,h.1,h.2.1,h.2.2.1,h.2.2.2,Field.points])
    (by
      intro i
      exact (configuration q suffix rows i).symm)
    (by
      rintro (i|i) h
      · rfl
      · by_cases assigned : i=0 ∨ i=1 ∨ i=2 ∨ i=6
        · simp [parsed,ready,assigned]
        · simp [configLink,assigned] at h)
  exact read.seq init


end ResidentRecipeReadCm

#print axioms ResidentRecipeReadCm.head

#print axioms ResidentRecipeReadCm.mounted
