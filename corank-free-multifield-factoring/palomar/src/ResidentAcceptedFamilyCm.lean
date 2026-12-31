/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AcceptedProposalAccessCm
public import MixedFamilyReadyCm
public import Batteries.Tactic.OpenPrivate
import all AcceptedProposalAccessCm

public section

/-! Build four callable accessors from the physical accepted catalogue
and its original coefficient initializer. Probe calls are mounted later. -/
noncomputable section
namespace ResidentAcceptedFamilyCm

open BitTape BitXCode BitYCost
open NativeMixedLedger (Family FieldSlot)
open NativeInitializedField (Proposal)
open RoughInitializedSetupPacket (Accepted)
open RoughReachedSetupData (numbers)
open BitYFamily (slot)
open BitYProbeCount (RNumbers access)
open BitYSetup (PricedRow)
open BitYSetup.Field (Strong)
open AcceptedProposalAccessCm (Matches)
open MixedFamilyReadyCm (CoreReady)
open private body from AcceptedProposalAccessCm

set_option maxRecDepth 34000
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 100000

@[expose] def model {N n m : ℕ} (P : FieldSlot m→Proposal N n) (sample : LateUniformProbeFamily.Tuple P) :
    Family N m where
  level := fun _=>n
  proposal := P
  bad := fun i=>(numbers (P i) (LateUniformProbeFamily.width N)).bad
  probeCount := fun i=>NativeProbeIdealField.count (P i)
  probes := fun i j=>(sample i j).val

private def metadata : T := .app .outer .arg
private def badBody : T := metadata.fst
private def countBody : T := metadata.snd.snd.snd.snd.fst

@[expose] def input (N n : ℕ) (rows init : T) := T.pair (num N) (.pair (num n) (.pair rows init))
def output (N n : ℕ) (rows init : T) :=
  T.pair (SharedProbeTablesCm.degrees N n rows)
    (.pair (AcceptedProposalAccessCm.accessor N n rows init)
      (.pair (.pair badBody (SharedProbeTablesCm.sizes N n rows))
        (.pair (.pair countBody (SharedProbeTablesCm.sizes N n rows)) .nil)))

private def pack : T :=
  let context := T.arg
  let init := T.outer.fst.snd.snd.snd
  let level := (T.literal BitYSetup.degree).mk context
  let selector := (T.literal BitYSetup.select).mk context
  let proposal := (T.literal body).mk (init.mk selector)
  let report := (T.literal BitYSetup.metadata).mk context
  let bad := (T.literal badBody).mk report
  let count := (T.literal countBody).mk report
  (level.mk (proposal.mk (bad.mk (count.mk (.literal .nil))))).mk (.literal (.bit true))

private def prepare : T :=
  .app (.lam pack) (T.arg.fst.mk (T.arg.snd.fst.mk (T.arg.snd.fst.mk T.arg.snd.snd.fst)))

def program := T.pair prepare .nil
def block := TreeIO.body program

theorem counted (N n : ℕ) (rows init : T) :
    Call program (input N n rows init) (.pair (output N n rows init) (.bit true)) 95 := by
  apply Call.body
  let ρ := TreeIO.frame prepare (input N n rows init) .nil
  let env := TreeIO.frame pack (BitYSetup.σ N n n rows) ρ
  have x : Within .arg ρ (input N n rows init) 2 := Within.arg
  have y : Within .arg env (BitYSetup.σ N n n rows) 2 := Within.arg
  have old : Within .outer env ρ 3 := Within.outer
  have level := (Within.literal (y:=BitYSetup.degree)).mk y
  have selector := (Within.literal (y:=BitYSetup.select)).mk y
  have proposal := (Within.literal (y:=body)).mk (old.left.right.right.right.mk selector)
  have met := (Within.literal (y:=BitYSetup.metadata)).mk y
  have bad := (Within.literal (y:=badBody)).mk met
  have count := (Within.literal (y:=countBody)).mk met
  have built := (level.mk (proposal.mk (bad.mk (count.mk (Within.literal (y:=T.nil)))))).mk
    (Within.literal (y:=T.bit true))
  exact (Within.app Within.lam (x.left.mk (x.right.left.mk (x.right.left.mk x.right.right.left))) built).mono
    (by decide)

theorem mounted (N n : ℕ) (rows init : T) :
    block.Exec (TreeIO.state (input N n rows init) true) (TreeIO.state (output N n rows init) true)
      (TreeIO.bill program (input N n rows init) (output N n rows init) true 95) :=
  TreeIO.one (counted N n rows init)

private theorem weaker {n : ℕ} {xs : List (Accepted n)} {rows : T}
    (h : RL (Strong n) xs rows) : RL (PricedRow n (access (n+3)+20)) xs rows := by
  induction xs generalizing rows with
  | nil => exact h
  | cons a xs ih =>
    obtain ⟨t,ts,rfl,rc,rs⟩ := h
    exact ⟨t,ts,rfl,rc.2,ih rs⟩

private theorem metadata_calls {a : RoughReachedSetupData.ProbeNumbers} {m z : T} {L k : ℕ}
    (i : FieldSlot k) (lookup : Call m (slot i) z L) (h : RNumbers a z) :
    Call (.pair badBody m) (slot i) (integer a.bad) (L+15) ∧
      Call (.pair countBody m) (slot i) (num a.count) (L+15) := by
  have a' := (lookup.run (ρ:=TreeIO.frame badBody (slot i) m) Within.outer Within.arg).fst
  have b := (lookup.run (ρ:=TreeIO.frame countBody (slot i) m) Within.outer Within.arg).snd.snd.snd.snd.fst
  rw [h.1] at a'
  rw [h.2.2.2.2.1] at b
  exact ⟨Call.body (a'.mono (by omega)),Call.body (b.mono (by omega))⟩

structure Bounds {N n : ℕ} (P : Proposal N n) (K : ℕ) : Prop where
  Q : P.Q.size≤K
  r : P.r.size≤K
  length : P.tape.length≤K
  base : ∀ j, (P.base j).natAbs.size≤K
  tape : ∀ j, (BitYSetup.Field.Guard.read P.tape j).natAbs.size≤K

theorem core {N n m U V K B : ℕ} (P : FieldSlot m→Proposal N n) (sample : LateUniformProbeFamily.Tuple P)
    {records : Accepted n × List (Accepted n)} {rows init : T}
    (size : records.2.length=m) (archived : RP (Strong n) (RL (Strong n)) records rows)
    (same : ∀ i, (SharedProbeTablesCm.field records size i).field=(P i).form)
    (address : ∀ i, Matches (SharedProbeTablesCm.field records size i) (P i))
    (coeff : ∀ i j, ((SharedProbeTablesCm.field records size i).field j).natAbs.size≤B)
    (actualBase : ∀ i, ∃ first base,
      Call init (num (SharedProbeTablesCm.field records size i).Q) first U ∧
      Call first (num (SharedProbeTablesCm.field records size i).r) base V ∧
      ∀ j, Call base (num j.val) (integer ((P i).base j)) K)
    (bounds : ∀ i, Bounds (P i) K) :
    CoreReady (model P sample) (output N n rows init)
      (SharedProbeTablesCm.visit N n m B (access (n+3)+20)+15+AcceptedProposalAccessCm.fee m U V+K) := by
  have priced : BitYSetup.PricedRows n n (access (n+3)+20) records rows := by
    obtain ⟨t,ts,rfl,hd,tl⟩ := archived
    exact ⟨t,ts,rfl,hd.2,weaker tl⟩
  have tables := SharedProbeTablesCm.install_tables (N:=N) size priced coeff
  intro i
  obtain ⟨row,chosen,strong⟩ := AcceptedProposalAccessCm.selector_call (N:=N) size archived i
  obtain ⟨first,base,left,right,oracle⟩ := actualBase i
  obtain ⟨proposal,repr,atBase⟩ :=
    AcceptedProposalAccessCm.projected (P i) i chosen strong.1 (address i) left right oracle
  obtain ⟨_,_,z,level,_,_,numeric,numGood,_⟩ := tables i
  obtain ⟨bad,count⟩ := metadata_calls i numeric numGood
  have data : BitIntegerProbeCursor.numbers N n (SharedProbeTablesCm.forms records size i)
      (LateUniformProbeFamily.width N) = numbers (P i) (LateUniformProbeFamily.width N) := by
    rw [SharedProbeTablesCm.forms,same i]
    exact BitIntegerProbeCursor.numbers_value (P i) _
  dsimp only at bad count
  rw [data] at bad count
  rw [(RoughReachedSetupData.numbers_exact (P i) (LateUniformProbeFamily.width N)).2.2.2.2.1] at count
  have limits := bounds i
  exact ⟨⟨_,level.mono (by omega),proposal.mono (by omega),repr,bad.mono (by omega),
    count.mono (by omega),fun j=>(atBase j).mono (by omega),limits.Q.trans (by omega),
    limits.r.trans (by omega),limits.length.trans (by omega),fun j=>(limits.base j).trans (by omega),
    fun j=>(limits.tape j).trans (by omega)⟩⟩

end ResidentAcceptedFamilyCm

#print axioms ResidentAcceptedFamilyCm.mounted

#print axioms ResidentAcceptedFamilyCm.core
