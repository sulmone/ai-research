/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AcceptedFieldArchiveCm
public import BitYFlagAccess
import all BitYFlagAccess

public section

/-! A retained accepted archive contains the address and the sampled
coefficient tape. Recover the base oracle from its retained initializer. -/
noncomputable section
namespace AcceptedProposalAccessCm

open BitTape BitXCode BitYCost
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughInitializedSetupPacket (Accepted)
open BitYFamily (slot)
open BitYProbeCount (RProposal access)
open BitYSetup (Row)
open BitYSetup.Field (Strong)

set_option maxRecDepth 30000
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 80000

private def fromRow : T :=
  let initial := T.outer.snd.snd.fst
  let q := T.arg.fst
  let r := T.arg.snd.fst
  let base := T.app (T.app initial q) r
  q.mk (r.mk (base.mk (T.arg.snd.snd.fst.mk (.literal .nil))))

private def body : T := .app (.lam fromRow) (.app T.outer.snd .arg)

@[expose] def selector (N n : ℕ) (rows : T) := T.pair BitYSetup.select (BitYSetup.σ N n n rows)
def accessor (N n : ℕ) (rows init : T) := T.pair body (.pair init (selector N n rows))

structure Matches {N n : ℕ} (a : Accepted n) (P : Proposal N n) : Prop where
  Q : P.Q=a.Q
  r : P.r=a.r
  tape : P.tape=a.coefficients

@[expose] def value (row base : T) :=
  T.pair row.left (.pair row.right.left (.pair base (.pair row.right.right.left .nil)))

theorem selector_call {N n m : ℕ} {records : Accepted n × List (Accepted n)} {rows : T}
    (size : records.2.length=m) (actual : RP (Strong n) (RL (Strong n)) records rows)
    (i : FieldSlot m) :
    ∃ row, Call (selector N n rows) (slot i) row (access m+30) ∧
      Strong n (SharedProbeTablesCm.field records size i) row := by
  obtain ⟨x,xs,rfl,head,tail⟩ := actual
  cases i with
  | none =>
    refine ⟨x,Call.body ((Within.no Within.arg Within.outer.right.right.right.left).mono (by omega)),head⟩
  | some i =>
    obtain ⟨v,ran,rel⟩ := BitYSetup.nth tail i.val (size.symm ▸ i.isLt)
    have speed : access i.val ≤ access m := by
      unfold access
      exact Nat.mul_le_mul i.isLt.le (by have := Nat.size_le_size i.isLt.le; omega)
    refine ⟨v,Call.body ((Within.yes Within.arg (Within.app Within.lam
      (Within.arg.left.mk Within.outer.right.right.right.right) (ran _))).mono (by omega)),rel⟩

@[expose] def fee (m A B : ℕ) := access m+A+B+85

theorem projected {N n m A B K : ℕ} {rows init row first base : T}
    {a : Accepted n} (P : Proposal N n) (i : FieldSlot m)
    (selected : Call (selector N n rows) (slot i) row (access m+30))
    (record : Row n a row) (matchField : Matches a P)
    (left : Call init (num a.Q) first A) (right : Call first (num a.r) base B)
    (oracle : ∀ j, Call base (num j.val) (integer (P.base j)) K) :
    Call (accessor N n rows init) (slot i) (value row base) (fee m A B) ∧
      RProposal N n P (value row base) ∧
      ∀ j, Call (value row base).right.right.left (num j.val) (integer (P.base j)) K := by
  have rq : row.left=num a.Q := record.1
  have rr : row.right.left=num a.r := record.2.1
  have scratch : Arrow (RF (n+2+1)) (fun _=>RI) P.base base := by
    intro j z h
    rw [show z=num j.val from h]
    exact ⟨_,(oracle j).value,rfl⟩
  constructor
  · apply Call.body
    let ρ := TreeIO.frame body (slot i) (.pair init (selector N n rows))
    let e := TreeIO.frame fromRow row ρ
    have raw : Within .arg e row 2 := Within.arg
    have q := raw.fst
    have r := raw.snd.fst
    have original : Within T.outer.snd.snd.fst e init 6 := Within.outer.right.right.left
    rw [rq] at q
    rw [rr] at r
    have built := right.run (left.run original q) r
    have packaged := raw.fst.mk (raw.snd.fst.mk (built.mk (raw.snd.snd.fst.mk
      (Within.literal (y:=T.nil)))))
    exact (Within.app Within.lam (selected.run Within.outer.right Within.arg) packaged).mono (by unfold fee; omega)
  · constructor
    · exact ⟨rq.trans (congrArg num matchField.Q.symm),
        rr.trans (congrArg num matchField.r.symm),scratch,
        matchField.tape ▸ record.2.2.1,rfl,rfl,rfl,rfl,trivial⟩
    · exact oracle

end AcceptedProposalAccessCm

#print axioms AcceptedProposalAccessCm.selector_call

#print axioms AcceptedProposalAccessCm.projected
