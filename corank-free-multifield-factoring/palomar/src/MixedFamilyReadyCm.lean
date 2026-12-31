/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MixedFamilyRouteCm
import all MixedFamilyRouteCm

@[expose] public section

/-! The routed level, proposal and metadata accessors share the already
merged compact probe bank. Each slot has one checked access bound. -/
noncomputable section
namespace MixedFamilyReadyCm

open BitTape BitXCode BitYCost
open NativeMixedLedger (Family FieldSlot)
open NativeInitializedField (Proposal)
open BitYFamily (slot)
open BitYProbeCount (RProposal access)
open BitYFlag (RProbe Slot Ready)
open MixedFamilyRouteCm (origin mix output routeFee)

set_option maxRecDepth 35000
set_option maxHeartbeats 4700000
set_option synthInstance.maxSize 80000

def source (main wide narrow : T) {k : ℕ} (i : FieldSlot (k+2)) :=
  match origin i with
  | .main=>main
  | .wide=>wide
  | .narrow _=>narrow

def argument {k : ℕ} (i : FieldSlot (k+2)) :=
  match origin i with
  | .main | .wide=>T.nil
  | .narrow j=>slot j

structure CoreFields {N n : ℕ} (P : Proposal N n) (badValue : ℤ) (countValue : ℕ)
    (f arg : T) (C : ℕ) where
  u : T
  level : Call f.left arg (num n) C
  proposal : Call f.right.left arg u C
  represented : RProposal N n P u
  bad : Call f.right.right.left arg (integer badValue) C
  count : Call f.right.right.right.left arg (num countValue) C
  request : ∀ j, Call u.right.right.left (num j.val) (integer (P.base j)) C
  Q : P.Q.size≤C
  r : P.r.size≤C
  len : P.tape.length≤C
  base : ∀ j, (P.base j).natAbs.size≤C
  tape : ∀ j, (BitYSetup.Field.Guard.read P.tape j).natAbs.size≤C

abbrev Core {N k : ℕ} (F : Family N k) (i : FieldSlot k) (f arg : T) (C : ℕ) :=
  CoreFields (F.proposal i) (F.bad i) (F.probeCount i) f arg C

def CoreReady {N k : ℕ} (F : Family N k) (f : T) (C : ℕ) :=
  ∀ i, Nonempty (Core F i f (slot i) C)

theorem from_ready {N k C : ℕ} {F : Family N k} {f : T}
    (ready : Ready F f C) : CoreReady F f C := by
  intro i
  obtain ⟨s⟩ := ready i
  exact ⟨⟨s.u,s.level,s.proposal,s.correct,s.bad,s.count,s.request,s.Q,s.r,s.len,s.base,s.tape⟩⟩

def ProbeReady {N k : ℕ} (F : Family N k) (compact : T) (C : ℕ) : Prop :=
  ∀ i, ∃ g, Call compact.left.left (slot i) g C ∧
    ∀ j : Fin (F.probeCount i), ∃ z, Call g (num j.val) z C ∧ RProbe (F.proposal i) (F.probes i j) z

theorem projected {N k : ℕ} (main wide : Family N 0) (narrow : Family N k)
    (a b c : T) (C : ℕ)
    (ma : CoreReady main a C) (wi : CoreReady wide b C) (na : CoreReady narrow c C)
    (i : FieldSlot (k+2)) :
    Nonempty (Core (mix main wide narrow) i (source a b c i) (argument i) C) := by
  cases i with
  | none => exact ma none
  | some i =>
    refine Fin.cases (wi none) (fun j=>?_) i
    exact Fin.cases (na none) (fun r=>na (some r)) j

private theorem lookup {k C : ℕ} (a b c : T) (p : T→T) (i : FieldSlot (k+2)) {v : T}
    (h : Call (p (source a b c i)) (argument i) v C) :
    Call (MixedFamilyRouteCm.route (p a) (p b) (p c)) (slot i) v (routeFee k C) := by
  apply MixedFamilyRouteCm.routed
  cases e : origin i <;> simpa only [source,argument,e] using h

theorem ready {N k C P : ℕ} (main wide : Family N 0) (narrow : Family N k)
    (a b c book : T)
    (core : ∀ i, Nonempty (Core (mix main wide narrow) i (source a b c i) (argument i) C))
    (probes : ProbeReady (mix main wide narrow) book P) :
    Ready (mix main wide narrow) (output a b c book) (routeFee k C+P) := by
  intro i
  obtain ⟨s⟩ := core i
  obtain ⟨g,found,hits⟩ := probes i
  choose p packed using hits
  have C_le : C≤routeFee k C+P := by unfold routeFee; omega
  have R_le : routeFee k C≤routeFee k C+P := by omega
  have P_le : P≤routeFee k C+P := by omega
  exact ⟨⟨s.u,g,p,(lookup a b c T.left i s.level).mono R_le,
    (lookup a b c (fun x=>x.right.left) i s.proposal).mono R_le,s.represented,
    (lookup a b c (fun x=>x.right.right.left) i s.bad).mono R_le,
    (lookup a b c (fun x=>x.right.right.right.left) i s.count).mono R_le,
    found.mono P_le,fun j=>(packed j).1.mono P_le,fun j=>(packed j).2,
    fun j=>(s.request j).mono C_le,s.Q.trans C_le,s.r.trans C_le,s.len.trans C_le,
    fun j=>(s.base j).trans C_le,fun j=>(s.tape j).trans C_le⟩⟩

theorem packed_probes {N k : ℕ} (F : Family N k)
    (x : LateUniformProbeFamily.Tuple F.proposal) (book : T) (B : ℕ)
    (same : book.left.left=Wave3GCompactProbeBook.packed F.proposal x)
    (count : ∀ i, F.probeCount i=NativeProbeIdealField.count (F.proposal i))
    (reach : ∀ i (j : Fin (F.probeCount i)), F.probes i j=
      (x i ⟨j.val,count i ▸ j.isLt⟩).val)
    (bound : ∀ i, NativeProbeIdealField.count (F.proposal i)≤B) :
    ProbeReady F book (access k+15+access B) := by
  intro i
  rw [same]
  obtain ⟨g,read,localProbe⟩ := Wave3GCompactProbeBook.packed_lookup F.proposal x i
  refine ⟨g,read.mono (by omega),?_⟩
  intro j
  let jj : Fin (NativeProbeIdealField.count (F.proposal i)) := ⟨j.val,count i ▸ j.isLt⟩
  obtain ⟨z,ran,valid⟩ := localProbe jj
  rw [reach i j]
  have charge := BitTape.Probe.Cache.access_mono (bound i)
  exact ⟨z,ran.mono (by omega),valid⟩

end MixedFamilyReadyCm

#print axioms MixedFamilyReadyCm.ready

#print axioms MixedFamilyReadyCm.packed_probes
