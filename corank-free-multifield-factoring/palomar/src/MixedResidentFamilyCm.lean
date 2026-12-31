/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ResidentAcceptedFamilyCm

public section

/-! The actual mixed recovery family has one Main head, one wide head,
and all exact narrow slots. Its fifth callable is the live merged book. -/
noncomputable section
namespace MixedResidentFamilyCm

open BitTape BitXCode BitYCost
open BitTape.Probe.Cache (vec bank item read_bank read_vec correct_item access_mono)
open NativeMixedLedger (Family FieldSlot)
open NativeInitializedField (Proposal)
open NativeProbeIdealField (count)
open BitYFamily (slot)
open BitYProbeCount (access)
open BitYFlag (RProbe Ready)
open ResidentAcceptedFamilyCm (model)
open MixedFamilyRouteCm (mix routeFee)

set_option maxRecDepth 32000
set_option maxHeartbeats 4700000
set_option synthInstance.maxSize 100000

@[expose] def head {N n m : ℕ} (P : FieldSlot m→Proposal N n) : FieldSlot 0→Proposal N n :=
  fun _=>P none

@[expose] def headBook {N n m : ℕ} {P : FieldSlot m→Proposal N n} (x : LateUniformProbeFamily.Tuple P) :
    LateUniformProbeFamily.Tuple (head P) := fun _=>x none

theorem selected_head {N n m C : ℕ} (P : FieldSlot m→Proposal N n)
    (x : LateUniformProbeFamily.Tuple P) (f : T) (core : MixedFamilyReadyCm.CoreReady (model P x) f C) :
    MixedFamilyReadyCm.CoreReady (model (head P) (headBook x)) f C := by
  intro i
  cases i with
  | none => exact core none
  | some i => exact Fin.elim0 i

@[expose] def slotTape {N n m : ℕ} (P : FieldSlot m→Proposal N n)
    (x : LateUniformProbeFamily.Tuple P) (i : FieldSlot m) := vec (fun j=>item (x i j))

@[expose] def compact {N n m : ℕ} (P : FieldSlot m→Proposal N n) (x : LateUniformProbeFamily.Tuple P) :=
  Wave3GCompactProbeMount.encoded P (some x)

theorem live_order {N n₀ n₁ n₂ m₀ m₁ k : ℕ}
    (P : FieldSlot m₀→Proposal N n₀) (W : FieldSlot m₁→Proposal N n₁)
    (A : FieldSlot k→Proposal N n₂)
    (x : LateUniformProbeFamily.Tuple P) (y : LateUniformProbeFamily.Tuple W)
    (z : LateUniformProbeFamily.Tuple A) :
    (MixedProbeBooksCm.merged (compact P x) (compact W y) (compact A z)).left.left =
      bank (MixedProbeBooksCm.order (slotTape P x none) (slotTape W y none)
        (slotTape A z none) (fun i=>slotTape A z (some i))) := by
  have same : MixedProbeBooksCm.merged (compact P x) (compact W y) (compact A z) =
      MixedProbeBooksCm.merged (MixedProbeBooksCm.packet (bank (m:=0) (fun _=>slotTape P x none)))
        (MixedProbeBooksCm.packet (bank (m:=0) (fun _=>slotTape W y none)))
        (MixedProbeBooksCm.packet (bank (fun i=>i.elim (slotTape A z none) (fun t=>slotTape A z (some t))))) := by
    rfl
  rw [same,MixedProbeBooksCm.exact]
  rfl

private theorem inner {N n m : ℕ} (P : FieldSlot m→Proposal N n)
    (x : LateUniformProbeFamily.Tuple P) (k B : ℕ) (i : FieldSlot m)
    (callable key : T) (paid : Call callable key (slotTape P x i) (access k+15))
    (bounded : count (P i)≤B) :
    ∃ g, Call callable key g (access k+15+access B) ∧
      ∀ j : Fin (count (P i)), ∃ t,
        Call g (num j.val) t (access k+15+access B) ∧ RProbe (P i) (x i j).val t := by
  refine ⟨_,paid.mono (by omega),?_⟩
  intro j
  have ran := read_vec (fun p=>item (x i p)) j
  have room := access_mono bounded
  exact ⟨_,ran.mono (by omega),correct_item _⟩

theorem probes {N n₀ n₁ n₂ m₀ m₁ k B : ℕ}
    (P : FieldSlot m₀→Proposal N n₀) (W : FieldSlot m₁→Proposal N n₁)
    (A : FieldSlot k→Proposal N n₂)
    (x : LateUniformProbeFamily.Tuple P) (y : LateUniformProbeFamily.Tuple W)
    (z : LateUniformProbeFamily.Tuple A) (book : T)
    (sealed : book=MixedProbeBooksCm.merged (compact P x) (compact W y) (compact A z))
    (mainCount : count (P none)≤B) (wideCount : count (W none)≤B)
    (narrowCount : ∀ i,count (A i)≤B) :
    MixedFamilyReadyCm.ProbeReady
      (mix (model (head P) (headBook x)) (model (head W) (headBook y)) (model A z)) book
      (access (k+2)+15+access B) := by
  let order := MixedProbeBooksCm.order (slotTape P x none) (slotTape W y none)
    (slotTape A z none) (fun i=>slotTape A z (some i))
  have read (i : FieldSlot (k+2)) : Call book.left.left (slot i) (order i) (access (k+2)+15) := by
    rw [sealed,live_order]
    exact read_bank order i
  intro i
  cases i with
  | none => exact inner P x _ B none _ _ (read none) mainCount
  | some i =>
    refine Fin.cases ?_ (fun j=>?_) i
    · exact inner W y _ B none _ _ (read (some 0)) wideCount
    · refine Fin.cases ?_ (fun r=>?_) j
      · exact inner A z _ B none _ _ (read (some (Fin.succ 0))) (narrowCount none)
      · exact inner A z _ B (some r) _ _ (read (some r.succ.succ)) (narrowCount (some r))

@[expose] def input (a b c book : T) := T.pair a (.pair b (.pair c book))

private def body : T :=
  let fn := T.literal ResidentAcceptedFamilyCm.program
  let a := (T.app fn T.arg.fst).fst
  let b := (T.app fn T.arg.snd.fst).fst
  let c := (T.app fn T.arg.snd.snd.fst).fst
  .app (.literal MixedFamilyRouteCm.program) (a.mk (b.mk (c.mk T.arg.snd.snd.snd)))

def program := T.pair body .nil
def block := TreeIO.body program

theorem mounted (N n₀ n₁ n₂ : ℕ) (ra rb rc ia ib ic book : T) :
    let a := ResidentAcceptedFamilyCm.output N n₀ ra ia
    let b := ResidentAcceptedFamilyCm.output N n₁ rb ib
    let c := ResidentAcceptedFamilyCm.output N n₂ rc ic
    let start := input (ResidentAcceptedFamilyCm.input N n₀ ra ia)
      (ResidentAcceptedFamilyCm.input N n₁ rb ib) (ResidentAcceptedFamilyCm.input N n₂ rc ic) book
    let final := MixedFamilyRouteCm.output a b c book
    block.Exec (TreeIO.state start true) (TreeIO.state final true)
      (TreeIO.bill program start final true 500) := by
  intro a b c start final
  apply TreeIO.one
  apply Call.body
  let ρ := TreeIO.frame body start .nil
  have x : Within .arg ρ start 2 := Within.arg
  have getA := ((ResidentAcceptedFamilyCm.counted N n₀ ra ia).run Within.literal x.left).left
  have getB := ((ResidentAcceptedFamilyCm.counted N n₁ rb ib).run Within.literal x.right.left).left
  have getC := ((ResidentAcceptedFamilyCm.counted N n₂ rc ic).run Within.literal x.right.right.left).left
  exact ((MixedFamilyRouteCm.counted a b c book).run Within.literal
    (getA.mk (getB.mk (getC.mk x.right.right.right)))).mono (by decide)

theorem ready {N n₀ n₁ n₂ m₀ m₁ k C B : ℕ}
    (P : FieldSlot m₀→Proposal N n₀) (W : FieldSlot m₁→Proposal N n₁)
    (A : FieldSlot k→Proposal N n₂)
    (x : LateUniformProbeFamily.Tuple P) (y : LateUniformProbeFamily.Tuple W)
    (z : LateUniformProbeFamily.Tuple A) (a b c book : T)
    (main : MixedFamilyReadyCm.CoreReady (model P x) a C)
    (wide : MixedFamilyReadyCm.CoreReady (model W y) b C)
    (narrow : MixedFamilyReadyCm.CoreReady (model A z) c C)
    (sealed : book=MixedProbeBooksCm.merged (compact P x) (compact W y) (compact A z))
    (mainCount : count (P none)≤B) (wideCount : count (W none)≤B)
    (narrowCount : ∀ i,count (A i)≤B) :
    Ready (mix (model (head P) (headBook x)) (model (head W) (headBook y)) (model A z))
      (MixedFamilyRouteCm.output a b c book) (routeFee k C+(access (k+2)+15+access B)) :=
  MixedFamilyReadyCm.ready _ _ _ _ _ _ _
    (MixedFamilyReadyCm.projected _ _ _ _ _ _ C (selected_head P x a main) (selected_head W y b wide) narrow)
    (probes P W A x y z book sealed mainCount wideCount narrowCount)

end MixedResidentFamilyCm

#print axioms MixedResidentFamilyCm.mounted

#print axioms MixedResidentFamilyCm.ready
