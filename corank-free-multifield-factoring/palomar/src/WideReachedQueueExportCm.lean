/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQueueArchiveCm
public import Batteries.Tactic.OpenPrivate

public section

/-! Replay the actual reverse reply archive into the forward rule
tape and reverse completion-certificate tape. -/
noncomputable section
namespace WideReachedQueueExportCm

open BitTape BitXCode BitTape.Packing BitTape.Private
open TreeIO (tape width)
open WideReachedQueueArchiveCm (Item Form certificates rules format emitter)
open PhysicalSignedPeelingCm (atomTree)

set_option maxRecDepth 24500
set_option maxHeartbeats 7300000

abbrev Port := Walk.Port ⊕ Walk.Port

local instance : DecidableEq Port := fun a b => Classical.decEq _ a b

@[expose] def bank (rule cert : Store Walk.Port Cell) : Store Port Cell := Sum.elim rule cert

@[expose] def rulesPort : Port := .inl .src
@[expose] def certPort : Port := .inr .out

private def ruleLink : Link Walk.Port Port where
  toSlot p := some (.inl p)
  fromSlot | .inl p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def certLink : Link Walk.Port Port where
  toSlot p := some (.inr p)
  fromSlot | .inr p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def duplicate := Block.copy (.inl Walk.Port.out : Port) (.inr .out) (by nofun)
private def layout (N : ℕ) := ruleLink.subcall (Walk.finish.seq (format N .rule))
private def certificate (N : ℕ) :=
  certLink.subcall ((Walk.finish.seq (format N .cert)).seq (Move.turn .src .out (by decide)))

def block (N : ℕ) := (duplicate.seq (layout N)).seq (certificate N)

@[expose] def fee {N : ℕ} (xs : List (Item N)) (M : ℕ) :=
  let raw := (batch Item.raw xs).length
  let cert := (PrivateCompletionDictionaryCm.frames (certificates xs)).length
  (3*raw+4)+1+(raw+1+1+
    Walk.price (WideReachedQueueArchiveCm.program N .rule)
      ((emitter (N:=N) .rule).fee M) xs.length)+1+
    ((raw+1+1+
      Walk.price (WideReachedQueueArchiveCm.program N .cert)
        ((emitter (N:=N) .cert).fee M) xs.length)+1+(cert+1))

theorem reached {N : ℕ} (xs : List (Item N)) (M : ℕ)
    (fits : ∀ x∈xs, ∀ kind : Form, x.room kind≤M) :
    (block N).Exec (bank (Walk.place [] T.nil (batch Item.raw xs).reverse) (Walk.place [] T.nil []))
      (bank (Walk.place (OrderedPhysicalPeelCm.frames atomTree (rules xs)) T.nil [])
        (Walk.place [] T.nil (PrivateCompletionDictionaryCm.frames (certificates xs)).reverse))
      (fee xs M) := by
  let raw := batch Item.raw xs
  let cert := PrivateCompletionDictionaryCm.frames (certificates xs)
  let rows := OrderedPhysicalPeelCm.frames atomTree (rules xs)
  let start := Walk.place [] T.nil raw.reverse
  let active := Walk.place raw T.nil []
  let a := Block.copy_exec (.inl Walk.Port.out : Port) (.inr .out) (by nofun)
    (m:=bank start (Walk.place [] T.nil [])) (s:=bank start start) (a:=raw.reverse)
    rfl rfl rfl (by rintro (_|i) h; rfl; cases i <;> first | rfl | exact (h rfl).elim)
  obtain ⟨rCost,rulesExec,rEq⟩ := WideReachedQueueArchiveCm.format_reached .rule xs M (fun x hx=>fits x hx .rule)
  obtain ⟨cCost,certExec,cEq⟩ := WideReachedQueueArchiveCm.format_reached .cert xs M (fun x hx=>fits x hx .cert)
  rw [WideReachedQueueArchiveCm.emit_rules] at rulesExec
  rw [WideReachedQueueArchiveCm.emit_certificates] at certExec
  have b := ruleLink.subrun ((Walk.finish_run raw T.nil).seq rulesExec)
    (m:=bank start start) (s:=bank (Walk.place rows T.nil []) start)
    (by intro p; rfl) (by intro p; rfl) (by rintro (_|_) h; cases h; rfl)
  have turned := Move.turn_exec (.src : Walk.Port) .out (by decide)
    (m:=Walk.place cert T.nil []) (s:=Walk.place [] T.nil cert.reverse) (x:=cert) (z:=[])
    rfl rfl rfl (by simp only [List.append_nil]; rfl)
    (by intro p h₁ h₂; cases p <;> first | rfl | exact (h₁ rfl).elim | exact (h₂ rfl).elim)
  have c := certLink.subrun (((Walk.finish_run raw T.nil).seq certExec).seq turned)
    (m:=bank (Walk.place rows T.nil []) start)
    (s:=bank (Walk.place rows T.nil []) (Walk.place [] T.nil cert.reverse))
    (by intro p; rfl) (by intro p; rfl) (by rintro (_|_) h; rfl; cases h)
  simpa only [block,duplicate,layout,certificate,fee,format,WideReachedQueueArchiveCm.program,rEq,cEq,
    raw,cert,rows,start,List.length_reverse] using (a.seq b).seq c

end WideReachedQueueExportCm

#print axioms WideReachedQueueExportCm.reached
