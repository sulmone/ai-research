/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideDirectCoefficientCm
public import WideAuxNumericScheduleCm
public import BitYMetadata
public import SharedProbeTablesCm
public import CofinalWideNumericCm
import all BitYMetadata

public section

/-! Read the literal accepted fresh wide row. Preserve its coefficient
closure and recompute the bad integer for that same form. -/
noncomputable section
namespace WideReachedResidentRowCm

open BitTape BitXCode BitYCost
open BitTape.Public (Field)
open BitYSetup.Field (Strong OutcomeR)
open RoughInitializedSetupPacket (Accepted)
open WideAuxNumericScheduleCm (Rates schedule mount)
open BitYBackend (Rate Cost)
open LateUniformProbeFamily (width)
open BitYFamily (widthFast)
open RelaxedDispatchCm (Mount)

set_option maxRecDepth 32500
set_option maxHeartbeats 5500000

structure Input where
  N : ℕ
  n : ℕ
  height : ℕ
  occurrence : ℕ
  ordinal : ℕ
  raw : T
  leaf : Accepted n
  saved : OutcomeR N (Strong n) (.row leaf) raw
  B : ℕ
  bound : ∀ j, (leaf.field j).natAbs.size≤B

@[expose] def geometry (x : Input) := SetupFromGeometryCm.packet x.N x.n x.height 1
@[expose] def entry (x : Input) := T.pair x.raw .nil
@[expose] def stamps (x : Input) := T.pair (num x.occurrence) (num x.ordinal)
@[expose] def input (x : Input) := T.pair (geometry x) (.pair (entry x) (stamps x))

@[expose] def closure (x : Input) := x.raw.right.left.right.right.right.left
@[expose] def bad (x : Input) := (BitIntegerProbeCursor.numbers x.N x.n x.leaf.field (width x.N)).bad
@[expose] def access (x : Input) := BitYProbeCount.access (x.n+3)+20

@[expose] def resident (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (x : Input) : Field x.N :=
  ⟨rh,grh,⟨x.height,0,0,⟨0,0,0⟩,[]⟩,x.leaf.Q,x.leaf.r,x.n+2,
    x.leaf.field,bad x,closure x,closure x,x.B,access x,x.saved.2.1.2,x.bound⟩

@[expose] def output (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (x : Input) :=
  T.pair (num x.ordinal) (.pair (num x.occurrence) (.pair (resident rh grh x).payload (num x.height)))

private def body : T :=
  let geo := T.arg.fst
  let N := geo.fst
  let n := geo.snd.fst
  let h := geo.snd.snd.fst
  let a := T.arg.snd.fst.fst.snd.fst
  let coefficients := a.snd.snd.snd.fst
  let d := T.app succCode (T.app succCode n)
  let w := T.app (BitYSeed.unary widthFast) N
  let metadata := T.app (.app (.app (.app BitYMetadata.code N) n) coefficients) w
  let payload := coefficients.mk (N.mk (d.mk (a.fst.mk (a.snd.fst.mk metadata.fst))))
  let number := T.arg.snd.snd
  (number.snd.mk (number.fst.mk (payload.mk h))).mk (.literal (.bit true))

def program := T.pair body .nil
def block := TreeIO.body program

@[expose] def fee (x : Input) :=
  (x.N.size+2)^BitYSeed.exp widthFast+
  (x.N.size+x.n+(width x.N).size+x.B+access x+2)^BitYMetadata.exponent+
  70*x.n.size+250

theorem counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (x : Input) :
    Call program (input x) (.pair (output rh grh x) (.bit true)) (fee x) := by
  apply Call.body
  let ρ := TreeIO.frame body (input x) .nil
  have src : Within .arg ρ (input x) 2 := .arg
  have hN := src.left.left
  have hn := src.left.right.left
  have hheight := src.left.right.right.left
  have row := src.right.left.left.snd.fst
  have coefficients : Within _ ρ (closure x) 11 := row.snd.snd.snd.fst
  have Q : Within T.arg.snd.fst.fst.snd.fst.fst ρ (num x.leaf.Q) 8 := by
    have q := row.fst
    rw [x.saved.2.1.1.1] at q
    exact q
  have r : Within T.arg.snd.fst.fst.snd.fst.snd.fst ρ (num x.leaf.r) 9 := by
    have ofs := row.snd.fst
    rw [x.saved.2.1.1.2.1] at ofs
    exact ofs
  have d := BitYPre.succ_apply (BitYPre.succ_apply hn)
  have inc : (x.n+1).size≤x.n.size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have prior := Nat.lt_size_self x.n
    omega
  have w := BitYSeed.unary_count widthFast hN
  have data := BitYMetadata.counted hN hn coefficients w x.saved.2.1.2 x.bound
  have payload := coefficients.mk (hN.mk (d.mk (Q.mk (r.mk data.left))))
  have numeral := src.right.right
  change Within body ρ _ _
  exact ((numeral.right.mk (numeral.left.mk (payload.mk hheight))).mk Within.literal).mono (by
    unfold fee access
    omega)

end WideReachedResidentRowCm

#print axioms WideReachedResidentRowCm.counted
