/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPublicWinningTailCm
public import CofinalScheduledWorkCm
public import CofinalScheduleBudgetSplitCm
public import Batteries.Tactic.OpenPrivate
import all ReachedPublicBlockReaderCm

@[expose] public section

/-! A successful measured native suffix is observed at its reached
control point whenever its exact work fits the public budget. -/
noncomputable section
namespace CofinalPublicForwardClockCm

open BitTape BitYBackend Filter FairStoppedSuffix FairStoppedSuffix.Reader
open CofinalPublicWinningTailCm (Landing Checked finish factorFlag)
open ReachedPublicBlockReadbackCm (readerAt)
open ReachedPublicBlockReaderCm (instruction)
open ScheduledNativeClockCm (gen)
open CofinalScheduleBudgetSplitCm (publicBudget)
open private follow terminal_read from ReachedPublicBlockReaderCm

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 7200000

theorem read_at {Tape Public : Type} (P : Draw.Block Tape) (q : P.PC)
    (m : Store (Tape⊕P.Aux) Cell) (budget : ℕ) (observe : Store Tape Cell→Public)
    {out : Store (Tape⊕P.Aux) Cell} {coins : List Bool} {work : ℕ}
    (ran : Draw.Runs P.rule q m P.done out coins work) (fits : work≤budget) (tail : List Bool) :
    (readerAt P q m budget observe).read (coins++tail)=
      some (some (observe (fun i=>out (.inl i))),tail) := by
  obtain ⟨used,paid,reached⟩ := follow P.rule P.done P.stopped ran
  have fit := paid.trans fits
  have got := reached (budget-used) tail
  rw [Nat.add_sub_of_le fit,terminal_read] at got
  rw [readerAt,execute_bind,got]
  rfl

theorem winner (C : Checked) (land : Landing C) (budget : ℕ)
    {out : Store (CofinalPublicWinningTailCm.Full C) Cell} {coins : List Bool} {work : ℕ}
    (ran : Draw.Runs C.raw.rule land.pc land.store C.raw.done out coins work)
    (fits : work≤budget) (factor : out (.inl .flag)=[Cell.bit true]) (tail : List Bool) :
    (finish C land budget).read (coins++tail)=some (true,tail) := by
  have seen : factorFlag (fun i=>out (.inl i))=true := by
    simp [factorFlag,factor]
  rw [finish,execute_bind,read_at C.raw land.pc land.store budget factorFlag ran fits tail,seen]
  rfl

theorem public_fits {X : ℕ→Type} (k : ℕ) {a : ℝ} {body : Cost X} (native : Rate a body)
    (room : a < (BitYCutoffCm.coefficient (gen k):ℝ)) :
    ∀ᶠ N : ℕ in atTop,∀ x, CofinalScheduledWorkCm.guardBound k body N x≤publicBudget k N := by
  have priced := CofinalScheduledWorkCm.guard_rate k native
  exact (CofinalScheduleBudgetSplitCm.fits k priced priced room room).mono (fun _ fit=>fit.2)

end CofinalPublicForwardClockCm

#print axioms CofinalPublicForwardClockCm.read_at
#print axioms CofinalPublicForwardClockCm.winner
#print axioms CofinalPublicForwardClockCm.public_fits
