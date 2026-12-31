/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideFromSavedPlanCm
public import CofinalFreshAuxCm
public import Batteries.Tactic.OpenPrivate
import all CofinalFreshAuxCm

public section

/-! Use the saved Main plan to open one wide field on a fresh address
and install its compact probe book on the physical setup ports. -/
noncomputable section
namespace CofinalWideSetupCm

open BitTape
open BitYBaseCalls (Coefficients)
open ProbePlanNumbersCm (Query)
open CofinalWideNumericCm (level height probeWidth fuel)
open CofinalFreshAuxCm (Setup Tape bank port)
open ExpandedRadixRecoveryCm (drawSub overlay_at)
open private setup numbers decode arm from CofinalFreshAuxCm

set_option maxRecDepth 32000
set_option maxHeartbeats 5200000

def prepare := ((decode.subcall WideFromSavedPlanCm.block).seq
  (numbers.subcall ExactAuxProbeInputCm.block)).seq (Order.Control.one arm)

def block := prepare.draw.seq (setup.drawSub FreshAuxSetupFromGeometryCm.block)

private def bare (N j f : ℕ) : Store Setup Cell :=
  FreshAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank (Compact.source N j f) (FreshSetupEntryCm.blank [] 0) [] [])
    (fun _ => [])

def initial (q : Query) (j f : ℕ) :=
  bank (ExactAuxProbeInputCm.start (WideFromSavedPlanCm.start q)) (bare q.N j f)

def ready (q : Query) (j f : ℕ) :=
  bank (ExactAuxProbeInputCm.afterNumbers q.N (level q) (probeWidth q) (fuel q) (WideFromSavedPlanCm.finished q))
    (FreshAuxSetupFromGeometryCm.store
      (FreshSetupEntryCm.bank (Compact.setup (Compact.bin q.N) (Compact.bin j) (Compact.bin f) [] [] [.bit true])
        (FreshSetupEntryCm.blank [] 0) [] []) (fun _ => []))

theorem numerals (q : Query) (j f : ℕ) : ∃ fee, prepare.Exec (initial q j f) (ready q j f) fee := by
  let computed := WideFromSavedPlanCm.finished q
  let a := bank (ExactAuxProbeInputCm.start computed) (bare q.N j f)
  let b := bank (ExactAuxProbeInputCm.afterNumbers q.N (level q) (probeWidth q) (fuel q) computed) (bare q.N j f)
  obtain ⟨_, read⟩ := WideFromSavedPlanCm.reached q
  have first := decode.subrun read (m:=initial q j f) (s:=a) (fun _=>rfl) (fun _=>rfl) (by
    rintro ((i|(_|_))|_) none
    · have impossible := none.symm.trans (decode.forward i (.inl (.inl i)) rfl)
      cases impossible
    · rfl
    · rfl
    · rfl)
  obtain ⟨_, packed⟩ := ExactAuxProbeInputCm.prepared_numbers q.N (level q) (probeWidth q) (fuel q) computed rfl
  have second := numbers.subrun packed (m:=a) (s:=b) (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|_) none
    · have impossible := none.symm.trans (numbers.forward i (.inl i) rfl)
      cases impossible
    · rfl)
  have flag : (Order.Control.one arm).Exec b (ready q j f) 1 := by
    apply Order.Control.exec
    rintro (_|(((i|_)|p)|_))
    · rfl
    · cases i <;> rfl
    · rfl
    · cases p <;> rfl
    · rfl
  exact ⟨_, (first.seq second).seq flag⟩

theorem connected (q : Query) (j f : ℕ) :
    ∀ i, FreshAuxSetupFromGeometryCm.initial q.N j f (level q) (height q) 1 (probeWidth q) (fuel q) i =
      ready q j f (port i) := by
  rintro (((c | (s | (_ | b))) | mid) | extra)
  · cases c <;> rfl
  · rfl
  · rfl
  · cases b <;> rfl
  · cases mid <;> rfl
  · rfl

theorem reached (q : Query) (j f : ℕ) (w : Stream)
    (openField : ∀ built, Coefficients q.N (level q) built → ∃ s bits price,
      FreshAuxProbeMountCm.block.Exec
        (FreshAuxProbeMountCm.start
          (SetupFromGeometryCm.readyBank q.N (level q) (height q) 1 (probeWidth q) (fuel q) built))
        s bits price ∧ Draw.Covers w 0 bits) :
    ∃ (out : Store Tape Cell) (s : Store FreshAuxProbeMountCm.Tape Cell) (bits : List Bool) (work : ℕ),
      block.Exec (initial q j f) out bits work ∧ Draw.Covers w 0 bits ∧
      ∀ i, out (port (FreshAuxSetupFromGeometryCm.auxPort i)) = s i := by
  obtain ⟨f0, pre⟩ := numerals q j f
  obtain ⟨localOut, s, bits, f1, opened, fair, probes⟩ := FreshAuxSetupFromGeometryCm.reached
    q.N j f (level q) (height q) 1 (probeWidth q) (fuel q) w openField
  have live := drawSub setup port (fun _ => rfl) opened (connected q j f)
  exact ⟨_,s,bits,f0+1+f1,by simpa only [block,List.nil_append] using pre.draw.seq live,
    fair,fun i => (overlay_at setup (ready q j f) localOut
      (i:=FreshAuxSetupFromGeometryCm.auxPort i) rfl).trans (probes i)⟩

end CofinalWideSetupCm

#print axioms CofinalWideSetupCm.reached
