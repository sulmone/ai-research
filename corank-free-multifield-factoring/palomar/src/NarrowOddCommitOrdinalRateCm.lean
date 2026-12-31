/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddNativeLocalRateCm
public import ReachedNarrowMultiRuleFramesCm
public import Batteries.Tactic.OpenPrivate
import all NarrowOddNativeLocalRateCm
import all ReachedNarrowMultiRuleFramesCm

@[expose] public section

/-! Pay the reached multiarchive certificate append and ordinal formatter
from their actual local room and aggregate certificate count. -/
noncomputable section
namespace NarrowOddCommitOrdinalRateCm

open Filter BitTape BitTape.Packing BitXCode BitYBackend
open TreeIO (width)
open BitTape.Packing.Walk (cells)
open NarrowOddCertificateSurveyCm (Item display visits)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (record)
open ReachedNarrowMultiRuleFramesCm (Multi)
open private bill_rate from NarrowOddNativeLocalRateCm
open private packer from ReachedNarrowMultiRuleFramesCm

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 5300000

variable {X : ℕ → Type}

theorem ledger_rate (cert : ∀ N,X N→Certificate) (book : ∀ N,X N→T) (xs : ∀ N,X N→List Item)
    (certificate : Rate 0 (fun N x=>width (record (cert N x))))
    (resident : Rate 0 (fun N x=>width (book N x)))
    (result : Rate 0 (fun N x=>width (.pair (cells (display (xs N x))) .nil)))
    (serialized : Rate 0 (fun N x=>(display (xs N x)).length))
    (counted : Rate 0 (fun N x=>visits (xs N x))) :
    Rate 0 (fun N x=>NarrowOddLedgerCommitCm.price (cert N x) (book N x) (xs N x)) := by
  let c := Rate.c (X:=X)
  have input : Rate 0 (fun N x=>width (.pair (record (cert N x)) (book N x))) := by
    simpa only [TreeIO.pair_width] using (certificate.add resident).add (c 1)
  have rendered := bill_rate NarrowOddCertificateSurveyCm.program
    (fun N x=>.pair (record (cert N x)) (book N x)) (fun N x=>.pair (cells (display (xs N x))) .nil)
    (fun _ _=>false) (fun N x=>visits (xs N x)) input result counted
  have work := (((((c 6).left certificate).add ((c 3).left resident)).add rendered).add
    ((c 12).left serialized)).add (c 30)
  apply work.mono
  exact Eventually.of_forall fun N x=>by
    unfold NarrowOddLedgerCommitCm.price TreeTapePairCm.fee
    omega

theorem ordinal_rate {a b : ℝ} (M start : Cost X) (rules : ∀ N,X N→List Multi)
    (room : Rate 0 M) (count : Rate a (fun N x=>(rules N x).length))
    (archiveCount : Rate b (fun N x=>ReachedNarrowMultiRuleFramesCm.count (rules N x)))
    (startWidth : Rate 0 (fun N x=>(start N x).size)) :
    Rate a (fun N x=>ReachedNarrowMultiRuleFramesCm.price (M N x) (rules N x).length) ∧
    Rate 0 (fun N x=>(start N x+ReachedNarrowMultiRuleFramesCm.count (rules N x)).size) := by
  refine ⟨Walk.price_rate packer.code (packer.fee_rate room) count,?_⟩
  apply ((startWidth.add archiveCount.size).add (Rate.c 1)).mono
  exact Eventually.of_forall fun N x=>by
    have sum := BitYArithmetic.size_add (start N x) (ReachedNarrowMultiRuleFramesCm.count (rules N x))
    omega

end NarrowOddCommitOrdinalRateCm

#print axioms NarrowOddCommitOrdinalRateCm.ledger_rate
#print axioms NarrowOddCommitOrdinalRateCm.ordinal_rate
