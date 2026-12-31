/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowTwoPassCommitCm
public import ReachedNarrowDriverCm

public section

/-! Publish the actual first/later narrow latches and certificate
logs, and the reached wide certificates, for the single erasure run. -/
noncomputable section
namespace NarrowErasureInputsCm

open BitTape
open ReachedNarrowCertificatesCm (firstAt laterAt gateAt)
open ReachedBandPrivateDriverCm (bandFailure)

set_option maxRecDepth 34500
set_option maxHeartbeats 5500000

abbrev Base := ReachedBandPrivateDriverCm.Tape
abbrev Narrow := NarrowTwoPassCommitCm.Tape
abbrev Tape (W : Type) := Narrow ⊕ (W ⊕ Base)

local instance {W : Type} : DecidableEq (Tape W) := Classical.decEq _

@[expose] def bank {W : Type} (n : Store Narrow Cell) (wide : Store W Cell) (run : Store Base Cell) :
    Store (Tape W) Cell := Sum.elim n (Sum.elim wide run)

@[expose] def firstLog {W : Type} : Tape W := .inr (.inr firstAt)
@[expose] def laterLog {W : Type} : Tape W := .inr (.inr laterAt)
@[expose] def firstLatch {W : Type} : Tape W := .inr (.inr (gateAt .firstFailure))
@[expose] def laterLatch {W : Type} : Tape W := .inr (.inr (.inl bandFailure))
@[expose] def wideLog {W : Type} : Tape W := .inr (.inr (gateAt .wide))

@[expose] def write {W : Type} (m : Store (Tape W) Cell) (dst : Tape W) (data : List Cell) : Store (Tape W) Cell :=
  fun i=>if i=dst then data else m i

private theorem at_dst {W : Type} (m : Store (Tape W) Cell) (dst : Tape W) (data : List Cell) :
    write m dst data dst = data := ite_eq_left rfl

private theorem elsewhere {W : Type} (m : Store (Tape W) Cell) {dst i : Tape W}
    (data : List Cell) (other : i≠dst) : write m dst data i=m i := ite_eq_right other

private def narrowFirst {W : Type} : Tape W := .inl NarrowTwoPassCommitCm.firstKeys
private def narrowLater {W : Type} : Tape W := .inl NarrowTwoPassCommitCm.laterKeys
private def narrowFirstMiss {W : Type} : Tape W := .inl NarrowTwoPassCommitCm.firstMiss
private def narrowLaterMiss {W : Type} : Tape W := .inl NarrowTwoPassCommitCm.laterMiss

private def copyFirst {W : Type} := Block.copy (narrowFirst : Tape W) firstLog (by nofun)
private def copyLater {W : Type} := Block.copy (narrowLater : Tape W) laterLog (by nofun)
private def copyFirstMiss {W : Type} := Block.copy (narrowFirstMiss : Tape W) firstLatch (by nofun)
private def copyLaterMiss {W : Type} := Block.copy (narrowLaterMiss : Tape W) laterLatch (by nofun)
private def copyWide {W : Type} (p : W) := Block.copy (.inr (.inl p) : Tape W) wideLog (by nofun)

def block {W : Type} (p : W) :=
  ((((copyFirst.seq copyLater).seq copyFirstMiss).seq copyLaterMiss).seq (copyWide p))

def installed {W : Type} (m : Store (Tape W) Cell) (p : W) :=
  write (write (write (write (write m firstLog (m narrowFirst)) laterLog (m narrowLater))
    firstLatch (m narrowFirstMiss)) laterLatch (m narrowLaterMiss)) wideLog (m (.inr (.inl p)))

theorem reached {W : Type} (p : W) (m : Store (Tape W) Cell)
    (first : m firstLog=[]) (later : m laterLog=[])
    (small : m firstLatch=[]) (large : m laterLatch=[]) (wide : m wideLog=[]) :
    ∃ work, (block p).Exec m (installed m p) work := by
  let m₁ := write m firstLog (m narrowFirst)
  let m₂ := write m₁ laterLog (m narrowLater)
  let m₃ := write m₂ firstLatch (m narrowFirstMiss)
  let m₄ := write m₃ laterLatch (m narrowLaterMiss)
  have a : (copyFirst : Block (Tape W)).Exec m m₁ (3*(m narrowFirst).length+4) :=
    Block.copy_exec _ _ _ rfl first (at_dst _ _ _) (fun _ h=>(elsewhere _ _ h).symm)
  have b : (copyLater : Block (Tape W)).Exec m₁ m₂ (3*(m narrowLater).length+4) :=
    Block.copy_exec _ _ _ (elsewhere _ _ (by nofun)) ((elsewhere _ _ (by nofun)).trans later)
      (at_dst _ _ _) (fun _ h=>(elsewhere _ _ h).symm)
  have c : (copyFirstMiss : Block (Tape W)).Exec m₂ m₃ (3*(m narrowFirstMiss).length+4) :=
    Block.copy_exec _ _ _ (by simp [m₂,m₁,write,firstLog,laterLog,narrowFirstMiss])
      (by calc
        m₂ firstLatch = m₁ firstLatch := elsewhere _ _ (by nofun)
        _ = m firstLatch := elsewhere _ _ (by nofun)
        _ = [] := small) (at_dst _ _ _) (fun _ h=>(elsewhere _ _ h).symm)
  have d : (copyLaterMiss : Block (Tape W)).Exec m₃ m₄ (3*(m narrowLaterMiss).length+4) :=
    Block.copy_exec _ _ _ (by simp [m₃,m₂,m₁,write,firstLog,laterLog,firstLatch,narrowLaterMiss])
      (by calc
        m₃ laterLatch = m₂ laterLatch := elsewhere _ _ (by nofun)
        _ = m₁ laterLatch := elsewhere _ _ (by nofun)
        _ = m laterLatch := elsewhere _ _ (by nofun)
        _ = [] := large)
      (at_dst _ _ _) (fun _ h=>(elsewhere _ _ h).symm)
  have e : (copyWide p).Exec m₄ (installed m p) (3*(m (.inr (.inl p))).length+4) :=
    Block.copy_exec _ _ _
      (by simp [m₄,m₃,m₂,m₁,write,firstLog,laterLog,firstLatch,laterLatch])
      (by calc
        m₄ wideLog = m₃ wideLog := elsewhere _ _ (by nofun)
        _ = m₂ wideLog := elsewhere _ _ (by nofun)
        _ = m₁ wideLog := elsewhere _ _ (by nofun)
        _ = m wideLog := elsewhere _ _ (by nofun)
        _ = [] := wide)
      (at_dst _ _ _) (fun _ h=>(elsewhere _ _ h).symm)
  exact ⟨_,(((a.seq b).seq c).seq d).seq e⟩

end NarrowErasureInputsCm

#print axioms NarrowErasureInputsCm.reached
