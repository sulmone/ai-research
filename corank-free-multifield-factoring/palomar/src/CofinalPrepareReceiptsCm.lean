/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalHistoryResidentMountCm
public import CofinalWidePortsMountCm
public import CofinalWinningSurveyMountCm

public section

/-! Prepare the first narrow callback, the wide field formatter, the
recovery readers, and the wide/stock survey headers from the live Main receipt. -/
noncomputable section
namespace CofinalPrepareReceiptsCm

open BitTape BitXCode
open CofinalWidePortsMountCm (write)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 172000

abbrev Tape := CofinalDriverLayoutCm.Tape
abbrev Recovery := ReachedBandPrivateDriverCm.Tape
abbrev Producer := PrivateMixedLedgersCm.Port

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def recoveryAt (p : Recovery) : Tape := .inr (.inr (.inr (.inl (NarrowWideFactorMountCm.tailAt p))))

@[expose] def signedEntry : Producer := .inl (.inl (.inl (.inr CappedPrivateDescendantBatchCm.descendantPort)))
@[expose] def solverSigned : Tape := recoveryAt (.inr (.inr (PrivateMixedDriverTailCm.liveAt (.inl signedEntry))))

@[expose] def stockTag : WideQualifiedMaskCm.Port := .inr (.inl (.inl CappedPrivateDescendantBatchCm.descendantPort))
@[expose] def stockReceipt : Tape := recoveryAt (.inr (.inl stockTag))

@[expose] def signedSource : Tape := .inr CofinalMainReceiptMountCm.signedAt
@[expose] def stockSource : Tape := .inr CofinalMainReceiptMountCm.wideAt
@[expose] def quotaSource : Tape := .inr (.inl (.inl (.inl (CofinalMainSignedMountCm.capPort (.inr .minimum)))))
@[expose] def quotaEntry : PrivateMixedSparsePortCm.Port := .inr (.inr (.inr (.inr (.inl false))))
@[expose] def solverQuota : Tape := recoveryAt (.inr (.inr (PrivateMixedDriverTailCm.liveAt quotaEntry)))

/-- The four `Walk.Port.ctx` tapes in the Stage-3 Wide exporter/scanner and Stage-4
erasure mask that require `TreeIO.tape T.nil = [.bit true]` before `wideRun` / `scan1` / `WideErasureUseCm`. -/
@[expose] def ruleCtxAt : Tape := .inr (.inr (.inr (.inl (NarrowWideFactorMountCm.wideAt (.inr (.inl (.inl .ctx)))))))
@[expose] def certCtxAt : Tape := .inr (.inr (.inr (.inl (NarrowWideFactorMountCm.wideAt (.inr (.inl (.inr .ctx)))))))
@[expose] def scanCtxAt : Tape := .inr (.inr (.inr (.inl (.inr .ctx))))
@[expose] def maskWalkCtxAt : Tape := recoveryAt (.inr (.inl (.inl (.inr (.inl .ctx)))))

private def signed := Block.copy signedSource solverSigned (by nofun)
private def stock := Block.copy stockSource stockReceipt (by nofun)
@[expose] def quota := Block.copy quotaSource solverQuota (by nofun)
@[expose] def seedNilCtx : Block Tape :=
  Order.Control.one (fun (_ : View Tape Cell) p =>
    if p = ruleCtxAt ∨ p = certCtxAt ∨ p = scanCtxAt ∨ p = maskWalkCtxAt then .push (.bit true) else .stay)

def recoveryRows : Block Tape := signed.seq stock

@[expose] def placed (m : Store Tape Cell) : Store Tape Cell :=
  write (write m solverSigned (m signedSource)) stockReceipt (m stockSource)

@[expose] def ready (m : Store Tape Cell) : Store Tape Cell := write (placed m) solverQuota (m quotaSource)

@[expose] def seeded (m : Store Tape Cell) : Store Tape Cell :=
  fun p => if p = ruleCtxAt ∨ p = certCtxAt ∨ p = scanCtxAt ∨ p = maskWalkCtxAt then TreeIO.tape T.nil else m p

@[expose] def prepared (m : Store Tape Cell) (x : CofinalWinningSurveyHeadersCm.Input) : Store Tape Cell :=
  seeded (CofinalWinningSurveyMountCm.installed (ready m) x)

theorem recovery_rows (m : Store Tape Cell) (es : m solverSigned=[]) (er : m stockReceipt=[]) :
    recoveryRows.Exec m (placed m) ((3*(m signedSource).length+4)+1+(3*(m stockSource).length+4)) := by
  let a := write m solverSigned (m signedSource)
  have same : a stockSource=m stockSource := ite_eq_right (by nofun)
  have free : a stockReceipt=[] := (show a stockReceipt=m stockReceipt from ite_eq_right (by nofun)).trans er
  have one : signed.Exec m a (3*(m signedSource).length+4) :=
    Block.copy_exec _ _ _ rfl es (ite_eq_left rfl) (fun _ h=>(ite_eq_right h).symm)
  have two : stock.Exec a (placed m) (3*(m stockSource).length+4) :=
    Block.copy_exec _ _ _ same free (ite_eq_left rfl) (fun _ h=>(ite_eq_right h).symm)
  exact one.seq two

theorem rows_at (m : Store Tape Cell) :
    placed m solverSigned=m signedSource ∧ placed m stockReceipt=m stockSource := by
  refine ⟨?_,ite_eq_left rfl⟩
  change (if solverSigned=stockReceipt then m stockSource else
    (if solverSigned=solverSigned then m signedSource else m solverSigned))=m signedSource
  rw [ite_eq_right (by nofun : solverSigned≠stockReceipt),ite_eq_left rfl]

theorem solver_quota (m : Store Tape Cell) (free : m solverQuota=[]) :
    quota.Exec (placed m) (ready m) (3*(m quotaSource).length+4) := by
  have source : placed m quotaSource=m quotaSource := by
    change (if quotaSource=stockReceipt then _ else if quotaSource=solverSigned then _ else _)=_
    rw [ite_eq_right (by nofun : quotaSource≠stockReceipt),ite_eq_right (by nofun : quotaSource≠solverSigned)]
  have destination : placed m solverQuota=[] := by
    change (if solverQuota=stockReceipt then _ else if solverQuota=solverSigned then _ else _)=_
    rw [ite_eq_right (by nofun : solverQuota≠stockReceipt),ite_eq_right (by nofun : solverQuota≠solverSigned),free]
  exact Block.copy_exec _ _ _ source destination (ite_eq_left rfl) (fun _ h=>(ite_eq_right h).symm)

theorem ready_other (m : Store Tape Cell) {p : Tape}
    (h1 : p ≠ solverSigned) (h2 : p ≠ stockReceipt) (h3 : p ≠ solverQuota) :
    ready m p = m p := by
  unfold ready placed write
  rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]

theorem seed_nil_ctx (m : Store Tape Cell)
    (h1 : m ruleCtxAt = []) (h2 : m certCtxAt = []) (h3 : m scanCtxAt = [])
    (h4 : m maskWalkCtxAt = []) :
    seedNilCtx.Exec m (seeded m) 1 := by
  apply Order.Control.exec
  intro p
  unfold seeded
  by_cases hp : p = ruleCtxAt ∨ p = certCtxAt ∨ p = scanCtxAt ∨ p = maskWalkCtxAt
  · rw [ite_eq_left hp, ite_eq_left hp]
    rcases hp with rfl | rfl | rfl | rfl
    · rw [h1]; rfl
    · rw [h2]; rfl
    · rw [h3]; rfl
    · rw [h4]; rfl
  · rw [ite_eq_right hp, ite_eq_right hp]
    rfl

theorem prepared_other (m : Store Tape Cell) (x : CofinalWinningSurveyHeadersCm.Input) {p : Tape}
    (h1 : p ≠ solverSigned) (h2 : p ≠ stockReceipt) (h3 : p ≠ solverQuota)
    (h4 : p ≠ CofinalWinningSurveyMountCm.wideAt) (h5 : p ≠ CofinalWinningSurveyMountCm.maskAt)
    (h6 : p ≠ ruleCtxAt) (h7 : p ≠ certCtxAt) (h8 : p ≠ scanCtxAt) (h9 : p ≠ maskWalkCtxAt) :
    prepared m x p = m p := by
  unfold prepared seeded CofinalWinningSurveyMountCm.installed write
  rw [ite_eq_right (by tauto : ¬(p = ruleCtxAt ∨ p = certCtxAt ∨ p = scanCtxAt ∨ p = maskWalkCtxAt)),
    ite_eq_right h5, ite_eq_right h4]
  exact ready_other m h1 h2 h3

theorem prepared_ports (m : Store Tape Cell) (x : CofinalWinningSurveyHeadersCm.Input) :
    prepared m x solverSigned = m signedSource ∧
    prepared m x stockReceipt = m stockSource ∧
    prepared m x solverQuota = m quotaSource ∧
    prepared m x CofinalWinningSurveyMountCm.wideAt =
      TreeIO.tape (CofinalWinningSurveyHeadersCm.wide x) ∧
    prepared m x CofinalWinningSurveyMountCm.maskAt =
      TreeIO.tape (CofinalWinningSurveyHeadersCm.mask x) ∧
    prepared m x ruleCtxAt = TreeIO.tape T.nil ∧
    prepared m x certCtxAt = TreeIO.tape T.nil ∧
    prepared m x scanCtxAt = TreeIO.tape T.nil ∧
    prepared m x maskWalkCtxAt = TreeIO.tape T.nil := by
  have hr := rows_at m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold prepared seeded CofinalWinningSurveyMountCm.installed ready write
    rw [ite_eq_right (by rintro (h | h | h | h) <;> cases h),
      ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
    exact hr.1
  · unfold prepared seeded CofinalWinningSurveyMountCm.installed ready write
    rw [ite_eq_right (by rintro (h | h | h | h) <;> cases h),
      ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
    exact hr.2
  · unfold prepared seeded CofinalWinningSurveyMountCm.installed ready write
    rw [ite_eq_right (by rintro (h | h | h | h) <;> cases h),
      ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_left rfl]
  · unfold prepared seeded CofinalWinningSurveyMountCm.installed write
    rw [ite_eq_right (by rintro (h | h | h | h) <;> cases h),
      ite_eq_right (by nofun), ite_eq_left rfl]
  · unfold prepared seeded CofinalWinningSurveyMountCm.installed write
    rw [ite_eq_right (by rintro (h | h | h | h) <;> cases h), ite_eq_left rfl]
  · unfold prepared seeded
    exact ite_eq_left (Or.inl rfl)
  · unfold prepared seeded
    exact ite_eq_left (Or.inr (Or.inl rfl))
  · unfold prepared seeded
    exact ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))
  · unfold prepared seeded
    exact ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))

/-- The fixed part of the post-Main preparer, including installing the wide
and stock survey headers on their first reader registers and seeding the four
Stage-3/4 `Walk.Port.ctx` tapes to `TreeIO.tape T.nil`. -/
def block : Block Tape :=
  ((((CofinalHistoryResidentMountCm.block.seq CofinalHistoryJobsMountCm.block).seq CofinalWidePortsMountCm.block).seq
    (recoveryRows.seq quota)).seq CofinalWinningSurveyMountCm.block).seq seedNilCtx

theorem reached {initial resident history wide : Store Tape Cell} {feeA feeB feeC : ℕ}
    (x : CofinalWinningSurveyHeadersCm.Input)
    (a : CofinalHistoryResidentMountCm.block.Exec initial resident feeA)
    (b : CofinalHistoryJobsMountCm.block.Exec resident history feeB)
    (c : CofinalWidePortsMountCm.block.Exec history wide feeC)
    (signedFree : wide solverSigned=[]) (stockFree : wide stockReceipt=[]) (quotaFree : wide solverQuota=[])
    (saved : wide CofinalWidePortsMountCm.savedAt = TreeIO.tape (ProbePlanNumbersCm.saved x.plan))
    (bounds : wide CofinalWinningSurveyMountCm.firstBoundsAt =
      TreeIO.tape (BandLowerDependenciesCm.bounds x.firstLo x.firstHi))
    (noWide : wide CofinalWinningSurveyMountCm.wideAt=[])
    (noMask : wide CofinalWinningSurveyMountCm.maskAt=[])
    (noRuleCtx : wide ruleCtxAt=[])
    (noCertCtx : wide certCtxAt=[])
    (noScanCtx : wide scanCtxAt=[])
    (noMaskWalkCtx : wide maskWalkCtxAt=[]) :
    ∃ work, block.Exec initial (prepared wide x) work ∧
      prepared wide x solverSigned = wide signedSource ∧
      prepared wide x stockReceipt = wide stockSource ∧
      prepared wide x solverQuota = wide quotaSource ∧
      prepared wide x CofinalWinningSurveyMountCm.wideAt =
        TreeIO.tape (CofinalWinningSurveyHeadersCm.wide x) ∧
      prepared wide x CofinalWinningSurveyMountCm.maskAt =
        TreeIO.tape (CofinalWinningSurveyHeadersCm.mask x) ∧
      prepared wide x ruleCtxAt = TreeIO.tape T.nil ∧
      prepared wide x certCtxAt = TreeIO.tape T.nil ∧
      prepared wide x scanCtxAt = TreeIO.tape T.nil ∧
      prepared wide x maskWalkCtxAt = TreeIO.tape T.nil := by
  have rows := recovery_rows wide signedFree stockFree
  have threshold := solver_quota wide quotaFree
  have hSaved : ready wide CofinalWidePortsMountCm.savedAt =
      TreeIO.tape (ProbePlanNumbersCm.saved x.plan) :=
    (ready_other wide (by nofun) (by nofun) (by nofun)).trans saved
  have hBounds : ready wide CofinalWinningSurveyMountCm.firstBoundsAt =
      TreeIO.tape (BandLowerDependenciesCm.bounds x.firstLo x.firstHi) :=
    (ready_other wide (by nofun) (by nofun) (by nofun)).trans bounds
  have hNoWide : ready wide CofinalWinningSurveyMountCm.wideAt = [] :=
    (ready_other wide (by nofun) (by nofun) (by nofun)).trans noWide
  have hNoMask : ready wide CofinalWinningSurveyMountCm.maskAt = [] :=
    (ready_other wide (by nofun) (by nofun) (by nofun)).trans noMask
  obtain ⟨wSurv, hSurv⟩ := CofinalWinningSurveyMountCm.reached (ready wide) x hSaved hBounds hNoWide hNoMask
  have hNoRule : CofinalWinningSurveyMountCm.installed (ready wide) x ruleCtxAt = [] := by
    unfold CofinalWinningSurveyMountCm.installed write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
    exact (ready_other wide (by nofun) (by nofun) (by nofun)).trans noRuleCtx
  have hNoCert : CofinalWinningSurveyMountCm.installed (ready wide) x certCtxAt = [] := by
    unfold CofinalWinningSurveyMountCm.installed write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
    exact (ready_other wide (by nofun) (by nofun) (by nofun)).trans noCertCtx
  have hNoScan : CofinalWinningSurveyMountCm.installed (ready wide) x scanCtxAt = [] := by
    unfold CofinalWinningSurveyMountCm.installed write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
    exact (ready_other wide (by nofun) (by nofun) (by nofun)).trans noScanCtx
  have hNoMaskWalk : CofinalWinningSurveyMountCm.installed (ready wide) x maskWalkCtxAt = [] := by
    unfold CofinalWinningSurveyMountCm.installed write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
    exact (ready_other wide (by nofun) (by nofun) (by nofun)).trans noMaskWalkCtx
  have hSeed := seed_nil_ctx (CofinalWinningSurveyMountCm.installed (ready wide) x)
    hNoRule hNoCert hNoScan hNoMaskWalk
  have hp := prepared_ports wide x
  exact ⟨_, ((((a.seq b).seq c).seq (rows.seq threshold)).seq hSurv).seq hSeed,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩

end CofinalPrepareReceiptsCm

#print axioms CofinalPrepareReceiptsCm.recovery_rows
#print axioms CofinalPrepareReceiptsCm.solver_quota
#print axioms CofinalPrepareReceiptsCm.seed_nil_ctx
#print axioms CofinalPrepareReceiptsCm.reached
