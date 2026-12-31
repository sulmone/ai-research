/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalFreshAuxCm
public import GroupedAuxGeometryPortsCm
import all CofinalFreshAuxCm
import all GroupedAuxGeometryPortsCm

public section

/-! Use the saved cofinal probe parameters for the grouped sampler.
Only the newly computed group geometry and unary inner count are
wired to the grouped setup's two distinct input ports. -/
noncomputable section
namespace CofinalGroupedAuxCm

open BitTape BitXCode
open ExpandedRadixRecoveryCm (injection drawSub overlay_at)
open BitYBaseCalls (Coefficients)
open GroupedAuxSetupFromGeometryCm (Tape initial)

set_option maxRecDepth 34000
set_option maxHeartbeats 5300000
set_option linter.constructorNameAsVariable false

abbrev Base := CofinalFreshAuxCm.Tape
abbrev Counts := GroupedAuxGeometryPortsCm.Tape
abbrev Open := GroupedAuxSetupFromGeometryCm.Tape
abbrev Scratch := FreshAuxPoolCm.Slot
abbrev Carrier := Base ⊕ (Counts ⊕ Scratch)

@[expose] def bank (base : Store Base Cell) (counts : Store Counts Cell) (scratch : Store Scratch Cell) :
    Store Carrier Cell := Sum.elim base (Sum.elim counts scratch)

private def pre := injection (J:=Carrier) Sum.inl (fun _ _ h=>Sum.inl.inj h)

@[expose] def countPort : Counts → Carrier
  | .inr .source => .inl (.inl CofinalFreshAuxCm.geometry)
  | i => .inr (.inl i)

private theorem countPort_inj : Function.Injective countPort := by
  rintro (i|i) (j|j) h
  · cases h; rfl
  · cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> cases h <;> rfl

private def count := injection countPort countPort_inj

open private port_inj from CofinalFreshAuxCm in
private theorem baseSetup_inj :
    Function.Injective (fun i : FreshSetupEntryCm.Tape => CofinalFreshAuxCm.port (.inl i)) := by
  intro i j h
  exact Sum.inl.inj (port_inj h)

@[expose] def openPort : Open → Carrier
  | .inl (.inl (.inl .d)) => .inr (.inl (.inr .geometry))
  | .inl i => .inl (CofinalFreshAuxCm.port (.inl i))
  | .inr (.inl i) => .inr (.inr i)
  | .inr (.inr ()) => .inr (.inl (.inr .unary))

private theorem openPort_inj : Function.Injective openPort := by
  rintro (i|i) (j|j) h
  · have general : ∀ (k : FreshSetupEntryCm.Tape), k≠.inl (.inl .d) →
        openPort (.inl k)=.inl (CofinalFreshAuxCm.port (.inl k)) := by
      rintro ((k|_)|_) no
      · cases k <;> first | rfl | exact (no rfl).elim
      · rfl
      · rfl
    by_cases hi : i=.inl (.inl .d)
    · subst i
      by_cases hj : j=.inl (.inl .d)
      · subst j; rfl
      · rw [general j hj] at h
        cases h
    · by_cases hj : j=.inl (.inl .d)
      · subst j
        rw [general i hi] at h
        cases h
      · rw [general i hi,general j hj] at h
        exact congrArg Sum.inl (baseSetup_inj (Sum.inl.inj h))
  · rcases i with ((i|_)|_) <;> rcases j with (_|_) <;> try cases h
    all_goals cases i <;> cases h
  · rcases i with (_|_) <;> rcases j with ((j|_)|_) <;> try cases h
    all_goals cases j <;> cases h
  · rcases i with (_|_) <;> rcases j with (_|_) <;> cases h <;> rfl

private def run := injection openPort openPort_inj

def block := ((pre.subcall CofinalFreshAuxCm.prepare).seq
  (count.subcall GroupedAuxGeometryPortsCm.block)).draw.seq
    (run.drawSub GroupedAuxSetupFromGeometryCm.block)

abbrev Plan := CofinalFreshAuxCm.Plan

private def emptyCounts : Store Counts Cell := fun _ => []
private def emptyScratch : Store Scratch Cell := fun _ => []

def start (p : Plan) (j f : ℕ) : Store Carrier Cell :=
  bank (CofinalFreshAuxCm.initial p j f) emptyCounts emptyScratch

@[expose] def n := CofinalFreshAuxCm.n
@[expose] def height := CofinalFreshAuxCm.height
@[expose] def fields := CofinalFreshAuxCm.fields
@[expose] def cutoff := CofinalFreshAuxCm.cutoff
@[expose] def fuel := CofinalFreshAuxCm.fuel

def prepared (p : Plan) (j f : ℕ) : Store Carrier Cell :=
  bank (CofinalFreshAuxCm.ready p j f)
    (fun i=>if i=.inr .source then [] else GroupedAuxGeometryPortsCm.settled p.N (n p) (height p) (fields p) i)
    emptyScratch

private theorem preserve_pre (p : Plan) (j f : ℕ) :
    ∃ work, ((pre.subcall CofinalFreshAuxCm.prepare).seq
      (count.subcall GroupedAuxGeometryPortsCm.block)).Exec (start p j f) (prepared p j f) work := by
  let mid := bank (CofinalFreshAuxCm.ready p j f) emptyCounts emptyScratch
  obtain ⟨_,warm⟩ := CofinalFreshAuxCm.numerals p j f
  have first := pre.subrun warm (m:=start p j f) (s:=mid) (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|_) h
    · have impossible := h.symm.trans (pre.forward i (.inl i) rfl)
      cases impossible
    · rfl)
  obtain ⟨_,numbers⟩ := GroupedAuxGeometryPortsCm.reached p.N (n p) (height p) (fields p)
  have second := count.subrun numbers (m:=mid) (s:=prepared p j f)
    (by rintro (i|i) <;> cases ‹_› <;> rfl)
    (by rintro (i|i) <;> cases ‹_› <;> rfl) (by
      rintro (i|(i|i)) off
      · rfl
      · rcases i with (i|i)
        · have impossible := off.symm.trans (count.forward (.inl i) (.inr (.inl (.inl i))) rfl)
          cases impossible
        · cases i <;> try rfl
          all_goals
            first
            | have bad := off.symm.trans (count.forward (.inr .decoded) _ rfl)
              cases bad
            | have bad := off.symm.trans (count.forward (.inr .geometry) _ rfl)
              cases bad
            | have bad := off.symm.trans (count.forward (.inr .individualCount) _ rfl)
              cases bad
            | have bad := off.symm.trans (count.forward (.inr .unary) _ rfl)
              cases bad
      · rfl)
  exact ⟨_,first.seq second⟩

theorem connected (p : Plan) (j f : ℕ) :
    ∀ i, initial p.N j f (n p) (height p) (GroupedAuxNumeralsCm.groups p.N) (fields p) (cutoff p) (fuel p) i =
      prepared p j f (openPort i) := by
  rintro (((c | (s | (_ | b))) | mid) | (_ | u))
  · cases c <;> rfl
  · rfl
  · rfl
  · cases b <;> rfl
  · cases mid <;> rfl
  · rfl
  · cases u; rfl

theorem reached (p : Plan) (j f : ℕ) (w : Stream)
    (openFields : ∀ built, Coefficients p.N (n p) built → ∃ s bits work,
      GroupedAuxProbeMountCm.block.Exec
        (GroupedAuxProbeMountCm.start
          (SetupFromGeometryCm.readyBank p.N (n p) (height p) (GroupedAuxNumeralsCm.groups p.N)
            (cutoff p) (fuel p) built) (fields p)) s bits work ∧ Draw.Covers w 0 bits) :
    ∃ (out : Store Carrier Cell) (s : Store GroupedAuxProbeMountCm.Tape Cell) (bits : List Bool) (work : ℕ),
      block.Exec (start p j f) out bits work ∧ Draw.Covers w 0 bits ∧
      ∀ i, out (openPort (GroupedAuxSetupFromGeometryCm.auxPort i)) = s i := by
  obtain ⟨f0,warmed⟩ := preserve_pre p j f
  obtain ⟨out,s,bits,f1,opened,fair,seen⟩ := GroupedAuxSetupFromGeometryCm.reached
    p.N j f (n p) (height p) (GroupedAuxNumeralsCm.groups p.N) (fields p) (cutoff p) (fuel p) w openFields
  have mounted := drawSub run openPort (fun _=>rfl) opened (connected p j f)
  exact ⟨_,s,bits,f0+1+f1,
    by simpa only [block,List.nil_append] using warmed.draw.seq mounted,
    fair,fun i=>(overlay_at run (prepared p j f) out (i:=GroupedAuxSetupFromGeometryCm.auxPort i) rfl).trans (seen i)⟩

end CofinalGroupedAuxCm

#print axioms CofinalGroupedAuxCm.reached
