/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalNeonTopHelperCm
import all Wave3GConcreteGoldenMasterCloseFinalNeonTopHelperCm
public import PrivateMixedLedgersCm
import all PhysicalSignedPeelingCm
import all WideErasureUseCm
import all CofinalCRTResidentContextsCm
public import HistoryDemandSurveyCm
import all ArchivedMixedMainCm
import all PairedSubstitutionPeelCm
import all SuccessfulDescendantMaskCm
import all ReachedCRTOutcomeCloseCm
import all RadixCompletionRecoveryCm
import all AddressPoolCm
import all BulkMarkedBatchJoinCm
import all PrivateMixedRationalViewCm
import all CappedPrivateFirstBandCm
import all CompactSourceTemplateCm
import all LedgerSelectedRowsCm
import all MainTerminalSurveyFormatCm
import all PrivateMixedRecoveryTailCm
import all QualifiedRetainedMainCm

@[expose] public section

/-! Section 3 of `TopHelperCm`:
1. `erasureMaxCapOf` & `erasureMaxCap_of_exec`: zero-double-counting port-length bound on
   `buildWideErasureConcrete` via `drawBlock_exec_zero_unique` + `bitTape_exec_length`.
2. `mixed_tree_width_le`, `inputMaxCapOf`, & `inputMaxCap_of_ledger`: exact port-length bound on
   `PrivateMixedDriverTailCm.Ledger.input`.
3. `concreteRoomRules` & `concreteRoomRules_fits_and_le`: unconditional `hWidths`, `hFitSlots`,
   `hFitRules`, and `concreteRoomRules ≤ B ^ 5` bound for `FibreBillWitnessCore.hRoomRules`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalNeonTopSec3Cm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open TreeIO (tape width word)
open CappedPrivateDescendantDemandCm (Record)
open InitialMainSignedLedgerCm (ReachedRow)
open LaterBandTargetLatchCm (missed latch)
open ReachedNarrowMultiRuleFramesCm (Multi)
open PrivateMixedDriverTailCm (Ledger)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open Wave3GConcreteGoldenWideExecBridgeCm (WideErasureConcreteResult buildWideErasureConcrete)
open Wave3GConcreteGoldenStage4InstCm (concreteMergedBook)
open Wave3GConcreteGoldenMasterCloseCm
open Wave3GConcreteGoldenMasterCloseWorkCm
open Wave3GConcreteGoldenMasterCloseFinalBaseCm
open Wave3GConcreteGoldenMasterCloseFinalMid1Cm
open Wave3GConcreteGoldenMasterCloseFinalMid2Cm
open Wave3GConcreteGoldenMasterCloseFinalMidCm
open Wave3GConcreteGoldenMasterCloseFinalNeonSec12Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopHelperCm

open PrivateMixedLedgersCm (work)
open private config from PhysicalSignedPeelingCm
open private reader select readerLink gateLink from WideErasureUseCm
open private countBody from CofinalCRTResidentContextsCm
open private width_num_ge_size factorsTree_len_and_width nat_pair_size_le_l
  wordTree_width_le_l entryTree_width_le_l archive_tree_sub_bounds
  from Wave3GConcreteGoldenMasterCloseFinalNeonTopHelperCm
open HistoryDemandSurveyCm (mainCode)

open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

/-! ### Section 3.1. `erasureMaxCapOf` & `erasureMaxCap_of_exec` -/

theorem walk_price_ge_12m (p : T) (m n : ℕ) (hn : 1 ≤ n) :
    12 * m + 8 ≤ Walk.price p m n := by
  unfold Walk.price Walk.unit
  have h1 : 1 * (12 * m + 8) ≤ n * (TreeIO.cubic p (600 * (m + 1)) + 12 * m + 6 + 2) :=
    Nat.mul_le_mul hn (by omega)
  omega

private theorem low_bits_len (k w : ℕ) : (BitTape.bits (BitTape.low k w)).length = w := by
  rw [BitTape.bits, List.length_map]
  have go : ∀ d r, (BitTape.digits k d r).length = r := by
    intro d r
    induction r generalizing d with
    | zero => rfl
    | succ r ih => simp [BitTape.digits, ih]
  exact go 0 w

private theorem template_len (w : ℕ) : (Tickets.template w).length = w := by
  simp [Tickets.template, BitTape.bits]

private theorem startRadix_port_len_le
    (band : Store LiveDescendantRadixMaskCm.Live Cell) (w bandMax : ℕ)
    (hBand : ∀ b : LiveDescendantRadixMaskCm.Live, (band b).length ≤ bandMax)
    (m : WideQualifiedMaskCm.Mask) :
    (WideQualifiedMaskCm.startRadix band w [] [] m).length ≤ 4 * w + 1 ∨
    (WideQualifiedMaskCm.startRadix band w [] [] m).length ≤ bandMax := by
  have hWSz : w.size ≤ w := Nat.size_le.mpr Nat.lt_two_pow_self
  have hNumW : (tape (num w)).length ≤ 4 * w + 1 := by
    rw [TreeIO.tape_len]
    have := BitTape.Genus.width_num w
    omega
  rcases m with (live | (wp | (gp | (cp | u))))
  · rcases live with (b | (rad | u))
    · exact Or.inr (hBand b)
    · refine Or.inl ?_
      rcases rad with (core | tb)
      · rcases core with (pq | (lk | rg))
        · rcases pq with (st | (bw | u2))
          · rcases st with (capP | (wP | u3))
            · change ([] : List Cell).length ≤ 4 * w + 1; simp
            · cases wP
              · change (Survey.records ([] : List (List ℕ)) 0).length ≤ 4 * w + 1
                simp [Survey.records, batch]
              · change (tape T.nil).length ≤ 4 * w + 1
                have : (tape T.nil).length = 1 := rfl
                omega
              · change ([] : List Cell).length ≤ 4 * w + 1; simp
              · change ([] : List Cell).length ≤ 4 * w + 1; simp
              · change ([] : List Cell).length ≤ 4 * w + 1; simp
            · cases u3; change ([] : List Cell).length ≤ 4 * w + 1; simp
          · cases bw
            · exact hNumW
            · change (Tickets.template w).length ≤ 4 * w + 1
              rw [template_len]; omega
          · cases u2; change ([] : List Cell).length ≤ 4 * w + 1; simp
        · cases lk <;> (change ([] : List Cell).length ≤ 4 * w + 1; simp)
        · cases rg
          · change (PrivateCompletionRegroupCm.replies w []).length ≤ 4 * w + 1
            simp [PrivateCompletionRegroupCm.replies, BitTape.output, BitTape.block]
          · change (BitTape.bits (BitTape.low 0 w)).length ≤ 4 * w + 1
            rw [low_bits_len]; omega
          · change ([] : List Cell).length ≤ 4 * w + 1; simp
          · change ([] : List Cell).length ≤ 4 * w + 1; simp
          · change ([] : List Cell).length ≤ 4 * w + 1; simp
          · change ([] : List Cell).length ≤ 4 * w + 1; simp
      · rcases tb with (wP | ex)
        · cases wP
          · change (PrivateCompletionDictionaryCm.frames []).length ≤ 4 * w + 1
            simp [PrivateCompletionDictionaryCm.frames, batch]
          · exact hNumW
          · change ([] : List Cell).length ≤ 4 * w + 1; simp
          · change ([] : List Cell).length ≤ 4 * w + 1; simp
          · change ([] : List Cell).length ≤ 4 * w + 1; simp
        · cases ex <;> (change ([] : List Cell).length ≤ 4 * w + 1; simp)
    · cases u; exact Or.inl (by change ([] : List Cell).length ≤ 4 * w + 1; simp)
  · refine Or.inl ?_
    cases wp
    · change ([] : List Cell).length ≤ 4 * w + 1; simp
    · change (tape T.nil).length ≤ 4 * w + 1
      have : (tape T.nil).length = 1 := rfl
      omega
    · change ([] : List Cell).length ≤ 4 * w + 1; simp
    · change ([] : List Cell).length ≤ 4 * w + 1; simp
    · change ([] : List Cell).length ≤ 4 * w + 1; simp
  · refine Or.inl ?_
    cases gp <;> (change ([] : List Cell).length ≤ 4 * w + 1; simp)
  · refine Or.inl ?_
    cases cp <;> (change ([] : List Cell).length ≤ 4 * w + 1; simp)
  · cases u; exact Or.inl (by change ([] : List Cell).length ≤ 4 * w + 1; simp)

def erasureMaxCapOf (eraseCost mainLen M wideLen wideCertW narLen narCertW reportLen : ℕ) : ℕ :=
  eraseCost + mainLen * (M + 1) + wideLen * (wideCertW + 1) + narLen * (narCertW + 1) + reportLen + 20

theorem erasureMaxCap_of_exec {N : ℕ} {valid : ℕ → T → Prop}
    (band : Store LiveDescendantRadixMaskCm.Live Cell)
    (source : Store WideMainDemandCm.Base Cell)
    (main : List (Record N))
    (wide narrow : List (PrivateCompletionDictionaryCm.ReachedTag valid))
    (firstReport : List Bool) (lower firstLo firstHi w M_er : ℕ)
    (readMain : band (.inl (.inl CappedPrivateFirstBandCm.ledger)) =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
    (sourceMain : source CappedPrivateDescendantBatchCm.descendantPort =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lower (FifthOwnRationalPopulation.rationalCutoff N)) ≤ M_er)
    (count : main.length.size ≤ M_er)
    (fitRaw : ∀ r ∈ main, width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤ M_er ∧
      Survey.wr (HistoryDemandSurveyCm.mainKeys lower (FifthOwnRationalPopulation.rationalCutoff N) r) ≤ M_er ∧
      HistoryDemandSurveyCm.mainFee lower (FifthOwnRationalPopulation.rationalCutoff N) r ≤ M_er)
    (time : 30 ≤ M_er)
    (rowWidth : Survey.largest (CappedPrivateDescendantDemandCm.requests lower
      (FifthOwnRationalPopulation.rationalCutoff N) main) ≤ w)
    (numericWidth : w ≤ M_er)
    (keyFit : ∀ k ∈ PrivateRadixQueriesCm.keys (CappedPrivateDescendantDemandCm.requests lower
      (FifthOwnRationalPopulation.rationalCutoff N) main) 0, k < 2 ^ w)
    (ticketFit : (PrivateRadixQueriesCm.keys (CappedPrivateDescendantDemandCm.requests lower
      (FifthOwnRationalPopulation.rationalCutoff N) main) 0).length ≤ 2 ^ w)
    (certFit : ∀ c ∈ PrivateCompletionDictionaryCm.records
        (WideCompletionGateCm.qualified firstReport wide narrow),
      PrivateRadixQueriesCm.primeKey c.1 < 2 ^ w ∧
      width (PrivateCompletionDictionaryCm.record c) ≤ M_er)
    (hMainPos : 1 ≤ main.length)
    (M wideCertW narCertW : ℕ)
    (hWideCertW : ∀ c ∈ PrivateCompletionDictionaryCm.records wide,
      width (PrivateCompletionDictionaryCm.record c) ≤ wideCertW)
    (hNarCertW : ∀ c ∈ PrivateCompletionDictionaryCm.records narrow,
      width (PrivateCompletionDictionaryCm.record c) ≤ narCertW)
    (hBandLen : ∀ b : LiveDescendantRadixMaskCm.Live,
      (band b).length ≤ main.length * (M + 1) + narrow.length * (narCertW + 1) + 1)
    (hSourceLen : ∀ b : WideMainDemandCm.Base,
      (source b).length ≤ main.length * (M + 1)) :
    let res := buildWideErasureConcrete band source main wide narrow firstReport
      lower firstLo firstHi w M_er readMain sourceMain ctx count fitRaw time rowWidth
      numericWidth keyFit ticketFit certFit
    let cap := erasureMaxCapOf res.eraseCost main.length M wide.length wideCertW
      narrow.length narCertW firstReport.length
    ∀ i : WideQualifiedMaskCm.Port, (res.erasure i).length ≤ cap := by
  intro res cap
  let hi := FifthOwnRationalPopulation.rationalCutoff N
  let certs := PrivateCompletionDictionaryCm.records (WideCompletionGateCm.qualified firstReport wide narrow)
  let req := CappedPrivateDescendantDemandCm.requests lower hi main
  let requested := WideErasureUseCm.finalRequests lower source main
  let gate := WideErasureUseCm.finalGate
    (PrivateCompletionDictionaryCm.records wide)
    (PrivateCompletionDictionaryCm.records narrow) firstReport
  let maskStart := WideQualifiedMaskCm.startRadix band w [] []
  let gateStart := WideErasureUseCm.initialGate
    (PrivateCompletionDictionaryCm.records wide)
    (PrivateCompletionDictionaryCm.records narrow) firstReport
  have a := readerLink.subrun
    (MainStockErasureRequestsCm.exec source lower firstLo firstHi M_er main sourceMain ctx count fitRaw)
    (m := WideQualifiedMaskCm.bank maskStart (WideErasureUseCm.initialRequests N lower source) gateStart [])
    (s := WideQualifiedMaskCm.bank maskStart requested gateStart [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | (_ | (_ | u))) h; rfl; cases h; rfl; cases u; rfl)
  have filtered := WideCompletionGateCm.exec
    (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records wide)).reverse
    (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records narrow)).reverse
    firstReport
  rw [← WideCompletionGateCm.certificate_frames] at filtered
  have b := gateLink.subrun filtered
    (m := WideQualifiedMaskCm.bank maskStart requested gateStart [])
    (s := WideQualifiedMaskCm.bank maskStart requested gate [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | (_ | (_ | u))) h; rfl; rfl; cases h; cases u; rfl)
  have certRead : gate .result = (PrivateCompletionDictionaryCm.frames certs).reverse := by
    change (PrivateCompletionDictionaryCm.frames
      (WideCompletionGateCm.qualified firstReport
        (PrivateCompletionDictionaryCm.records wide)
        (PrivateCompletionDictionaryCm.records narrow))).reverse = _
    rw [← WideErasureUseCm.records_qualified]
  obtain ⟨last', used, _, _⟩ := WideQualifiedMaskCm.mounted band requested gate main
    (WideCompletionGateCm.qualified firstReport wide narrow) lower firstLo firstHi w M_er
    readMain rfl certRead time (fun r h => (fitRaw r h).1) rowWidth numericWidth keyFit ticketFit certFit
  have hExec2 : WideErasureUseCm.block.Exec _ _ res.eraseCost := (a.seq b).seq used
  have hOutEq := drawBlock_exec_zero_unique res.erased.draw hExec2.draw
  let rFee := MainStockErasureRequestsCm.fee firstLo firstHi M_er main
  let gFee := WideCompletionGateCm.fee
    (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records wide)).reverse
    (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records narrow)).reverse
    firstReport
  let qFee := WideQualifiedMaskCm.setupFee req certs + 1 +
    DescendantInstalledRadixMaskCm.fee w M_er certs req + 1 +
    SuccessfulDescendantMaskCm.qualifyFee
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main)
      (MainOutcomeBitsCm.flags main) (DescendantMaskCountCm.decisions certs req) M_er
  have hCostEq : res.eraseCost = rFee + 1 + gFee + 1 + qFee := rfl
  have hRFeeGe : 4 * w + 1 ≤ rFee := by
    have hCapGe : M_er ≤ BitTape.Packing.Survey.cap M_er := by
      unfold BitTape.Packing.Survey.cap; omega
    have hEmFeeGe : BitTape.Packing.Survey.cap M_er ≤
        (Survey.solver mainCode).fee (BitTape.Packing.Survey.cap M_er) := by
      unfold BitTape.Packing.Emits.fee; omega
    have hPGe := walk_price_ge_12m
      (Survey.solver mainCode).code
      ((Survey.solver mainCode).fee (BitTape.Packing.Survey.cap M_er))
      main.length hMainPos
    have hPGe' : 12 * M_er + 8 ≤ HistoryDemandSurveyCm.mainPrice M_er main.length := by
      unfold HistoryDemandSurveyCm.mainPrice
      have := hCapGe.trans hEmFeeGe
      omega
    have hRGe : HistoryDemandSurveyCm.mainPrice M_er main.length ≤ rFee := by
      unfold rFee MainStockErasureRequestsCm.fee; dsimp only; omega
    omega
  have hFlagsLen : (MainOutcomeBitsCm.flags main).length = main.length := by
    simp [MainOutcomeBitsCm.flags]
  have hQFeeM : 9 * M_er + 5 ≤ qFee := by
    have hWGe := walk_price_ge_12m MainOutcomeBitsCm.program M_er
      (MainOutcomeBitsCm.flags main).length (hFlagsLen ▸ hMainPos)
    have hQualGe : ∀ (rL wP sL kL cL cdW : ℕ), 12 * M_er + 8 ≤ wP →
        9 * M_er + 5 ≤
          ((((((3 * rL + 4 + 1 + (rL + 1)) + 1 + wP) + 1 + (4 * sL + 7)) + 1 + (3 * kL + 4)) + 1 +
            (sL + 1 + 1 + (cL + 1))) + 1 + (3 * cL + 4)) + 1 + (5 * cL + cdW + 1) := by
      intros; omega
    have h1 : 9 * M_er + 5 ≤ SuccessfulDescendantMaskCm.qualifyFee
        (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main)
        (MainOutcomeBitsCm.flags main) (DescendantMaskCountCm.decisions certs req) M_er := by
      unfold SuccessfulDescendantMaskCm.qualifyFee
      exact hQualGe _ _ _ _ _ _ hWGe
    exact h1.trans (Nat.le_add_left _ _)
  have hQFeeRec : (Survey.records req 0).length ≤ qFee := by
    have hSetupGe : ∀ (sL cL : ℕ), sL ≤ (3 * sL + 4 + 1 + (3 * cL + 4)) + 1 + (cL + 1) := by
      intros; omega
    have h1 : (Survey.records req 0).length ≤ WideQualifiedMaskCm.setupFee req certs :=
      hSetupGe _ _
    have h2 : ∀ (x y z : ℕ), x ≤ x + 1 + y + 1 + z := by intros; omega
    exact h1.trans (h2 _ _ _)
  have hWideFramesLen : (PrivateCompletionDictionaryCm.frames
      (PrivateCompletionDictionaryCm.records wide)).length ≤ wide.length * (wideCertW + 1) := by
    have h1 := batch_length PrivateCompletionDictionaryCm.record
      (PrivateCompletionDictionaryCm.records wide) hWideCertW
    simpa only [PrivateCompletionDictionaryCm.frames, PrivateCompletionDictionaryCm.records,
      List.length_map] using h1
  have hNarFramesLen : (PrivateCompletionDictionaryCm.frames
      (PrivateCompletionDictionaryCm.records narrow)).length ≤ narrow.length * (narCertW + 1) := by
    have h1 := batch_length PrivateCompletionDictionaryCm.record
      (PrivateCompletionDictionaryCm.records narrow) hNarCertW
    simpa only [PrivateCompletionDictionaryCm.frames, PrivateCompletionDictionaryCm.records,
      List.length_map] using h1
  intro i
  rw [hOutEq]
  rcases i with (m | (d | (g | u)))
  · have hStep := bitTape_exec_length used (.inl m)
    change (_ : List Cell).length ≤ (maskStart m).length + qFee at hStep
    rcases startRadix_port_len_le band w
        (main.length * (M + 1) + narrow.length * (narCertW + 1) + 1) hBandLen m with hW | hB
    · have hAr : ∀ (a b rF gF qF c0 : ℕ), a ≤ b + qF → b ≤ 4 * w + 1 → 4 * w + 1 ≤ rF →
          rF + 1 + gF + 1 + qF ≤ c0 → a ≤ c0 := by intros; omega
      exact hAr _ _ rFee gFee qFee cap hStep hW hRFeeGe
        (by
          dsimp only [cap, erasureMaxCapOf]; rw [hCostEq]
          have hL : ∀ x b1 b2 b3 b4 : ℕ, x ≤ x + b1 + b2 + b3 + b4 + 20 := by intros; omega
          exact hL _ _ _ _ _)
    · have hAr : ∀ (a b rF gF qF mB wB nB rp : ℕ),
          a ≤ b + qF → b ≤ mB + nB + 1 →
          a ≤ (rF + 1 + gF + 1 + qF) + mB + wB + nB + rp + 20 := by intros; omega
      dsimp only [cap, erasureMaxCapOf]
      rw [hCostEq]
      exact hAr _ _ rFee gFee qFee _ _ _ _ hStep hB
  · change (requested d).length ≤ cap
    rcases d with (srcP | (dictP | u2))
    · exact (hSourceLen srcP).trans (by
        dsimp only [cap, erasureMaxCapOf]
        have hAr : ∀ e mB wB nB r : ℕ, mB ≤ e + mB + wB + nB + r + 20 := by intros; omega
        exact hAr _ _ _ _ _)
    · rcases dictP with (p1 | p2)
      · cases p1
        · change (tape (WideMainDemandCm.info lower hi main).h).length ≤ cap
          rw [TreeIO.tape_len]
          have hLargLe : (Survey.largest req).size ≤ M_er :=
            ((Nat.size_le.mpr Nat.lt_two_pow_self).trans rowWidth).trans numericWidth
          have hInfoW : width (WideMainDemandCm.info lower hi main).h ≤ 9 * M_er + 5 := by
            unfold WideMainDemandCm.info Survey.Before.Info.h Survey.state
            simp only [TreeIO.pair_width]
            have h1 := ctx
            have h2 : width (num main.length) ≤ 4 * M_er + 1 :=
              (BitTape.Genus.width_num main.length).trans
                (Nat.add_le_add_right (Nat.mul_le_mul_left 4 count) 1)
            have h3 : width (num (Survey.largest (WideMainDemandCm.demand lower hi main))) ≤ 4 * M_er + 1 :=
              (BitTape.Genus.width_num _).trans
                (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hLargLe) 1)
            have hAr : ∀ a b c : ℕ, a ≤ M_er → b ≤ 4 * M_er + 1 → c ≤ 4 * M_er + 1 →
                b + (c + a + 1) + 1 ≤ 9 * M_er + 5 := by intros; omega
            exact hAr _ _ _ h1 h2 h3
          have hToCap : qFee ≤ cap := by
            dsimp only [cap, erasureMaxCapOf]; rw [hCostEq]
            have hAr : ∀ rF gF qF mB wB nB r : ℕ,
                qF ≤ (rF + 1 + gF + 1 + qF) + mB + wB + nB + r + 20 := by intros; omega
            exact hAr _ _ _ _ _ _ _
          exact (hInfoW.trans hQFeeM).trans hToCap
        · change (Survey.records req 0).length ≤ cap
          have hToCap : qFee ≤ cap := by
            dsimp only [cap, erasureMaxCapOf]; rw [hCostEq]
            have hAr : ∀ rF gF qF mB wB nB r : ℕ,
                qF ≤ (rF + 1 + gF + 1 + qF) + mB + wB + nB + r + 20 := by intros; omega
            exact hAr _ _ _ _ _ _ _
          exact hQFeeRec.trans hToCap
      · cases p2 <;> (change ([] : List Cell).length ≤ cap; simp)
    · cases u2; change ([] : List Cell).length ≤ cap; simp
  · change (gate g).length ≤ cap
    cases g
    · change (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records wide)).reverse.length ≤ cap
      rw [List.length_reverse]
      refine hWideFramesLen.trans ?_
      dsimp only [cap, erasureMaxCapOf]; omega
    · change (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records narrow)).reverse.length ≤ cap
      rw [List.length_reverse]
      refine hNarFramesLen.trans ?_
      dsimp only [cap, erasureMaxCapOf]; omega
    · change (latch (missed firstReport)).length ≤ cap
      have hL1 : (latch (missed firstReport)).length ≤ 1 := by
        unfold latch; split_ifs <;> simp
      refine hL1.trans ?_
      dsimp only [cap, erasureMaxCapOf]; omega
    · change ([] : List Cell).length ≤ cap; simp
    · change (PrivateCompletionDictionaryCm.frames
          (WideCompletionGateCm.qualified firstReport
            (PrivateCompletionDictionaryCm.records wide)
            (PrivateCompletionDictionaryCm.records narrow))).reverse.length ≤ cap
      rw [WideCompletionGateCm.certificate_frames, List.length_append, List.length_reverse]
      have hEligLen : (WideCompletionGateCm.eligible firstReport
          (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records wide)).reverse).length ≤
          wide.length * (wideCertW + 1) := by
        unfold WideCompletionGateCm.eligible
        split_ifs
        · simp
        · rw [List.length_reverse]; exact hWideFramesLen
      dsimp only [cap, erasureMaxCapOf]; omega
  · cases u; change ([] : List Cell).length ≤ cap; simp

/-! ### Section 3.2. `mixed_tree_width_le`, `inputMaxCapOf`, & `inputMaxCap_of_ledger` -/

private theorem width_left_le_s3 (t : T) : width t.left ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b => change width a ≤ width (.pair a b); rw [TreeIO.pair_width]; omega

private theorem width_right_le_s3 (t : T) : width t.right ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b => change width b ≤ width (.pair a b); rw [TreeIO.pair_width]; omega

theorem mixed_tree_width_le (book body : T) :
    width (MainExpandedFlagsCm.Resident.tree ⟨book, CofinalCRTResidentContextsCm.counts body, 0⟩) ≤
      width book + width body + width (CofinalCRTResidentContextsCm.counts .nil) + 20 := by
  unfold MainExpandedFlagsCm.Resident.tree CofinalCRTResidentContextsCm.counts
  simp only [TreeIO.pair_width]
  have hSub : width body.right.right.right.left ≤ width body :=
    (width_left_le_s3 _).trans ((width_right_le_s3 _).trans
      ((width_right_le_s3 _).trans (width_right_le_s3 _)))
  omega

theorem mixed_tree_width_le_any_cost (r : MainExpandedFlagsCm.Resident) (body : T)
    (hCnt : r.counts = CofinalCRTResidentContextsCm.counts body) :
    width r.tree ≤ width r.book + width body + width (CofinalCRTResidentContextsCm.counts .nil) + 20 := by
  unfold MainExpandedFlagsCm.Resident.tree
  rw [hCnt]
  unfold CofinalCRTResidentContextsCm.counts
  simp only [TreeIO.pair_width]
  have hSub : width body.right.right.right.left ≤ width body :=
    (width_left_le_s3 _).trans ((width_right_le_s3 _).trans
      ((width_right_le_s3 _).trans (width_right_le_s3 _)))
  omega

def inputMaxCapOf {N : ℕ} (l : Ledger N) (erasureMaxCap M narFrmCap rowCount : ℕ) : ℕ :=
  erasureMaxCap +
    l.original.length * (M + 1) +
    (OrderedPhysicalPeelCm.frames atomTree l.resident.wide).length +
    (OrderedPhysicalPeelCm.frames atomTree l.resident.narrow).length +
    width l.resident.probes.mixed.tree +
    l.resident.probes.archive.length * (narFrmCap + 20) +
    16 * (WideAuxJobInputCm.origin rowCount N).size + 100

theorem inputMaxCap_of_ledger {N : ℕ} (l : Ledger N)
    (erasureMaxCap M narFrmCap rowCount : ℕ)
    (hErMax : ∀ j, (l.resident.erasure j).length ≤ erasureMaxCap)
    (hCtx : l.context = .nil)
    (hAux : l.resident.aux = .nil)
    (hSigned : ∀ sp, (l.signedTape sp).length ≤ l.original.length * (M + 1))
    (hBaseLe : l.resident.probes.base ≤ WideAuxJobInputCm.origin rowCount N)
    (hWideBaseLe : l.resident.probes.wideBase ≤ WideAuxJobInputCm.origin rowCount N)
    (hArcFrameW : ∀ pub ∈ l.resident.probes.archive,
      width (CorrectedPublicLowerDemandCm.frame pub) ≤ narFrmCap + 12) :
    ∀ p, (l.input p).length ≤ inputMaxCapOf l erasureMaxCap M narFrmCap rowCount := by
  let cap := inputMaxCapOf l erasureMaxCap M narFrmCap rowCount
  have h10 : 10 ≤ cap := by dsimp only [cap, inputMaxCapOf]; omega
  have hProbesTreeW : width l.resident.probes.tree ≤
      width l.resident.probes.mixed.tree +
        l.resident.probes.archive.length * (narFrmCap + 20) +
        16 * (WideAuxJobInputCm.origin rowCount N).size + 20 := by
    unfold MixedExpandedFlagsCm.Resident.tree PairedArchiveParityOrdinalCm.table
    simp only [TreeIO.pair_width]
    have hBSz := Nat.size_le_size hBaseLe
    have hWSz := Nat.size_le_size hWideBaseLe
    have h1 := BitTape.Genus.width_num l.resident.probes.base
    have h2 := BitTape.Genus.width_num l.resident.probes.wideBase
    have hRowsW : ∀ xs : List CorrectedPrivateSurveyCm.Public,
        (∀ pub ∈ xs, width (CorrectedPublicLowerDemandCm.frame pub) ≤ narFrmCap + 12) →
        width (ReversePublicFrontierTreeCm.rows xs) ≤ xs.length * (narFrmCap + 13) + 1 := by
      intro xs hxs
      induction xs with
      | nil => simp [ReversePublicFrontierTreeCm.rows]
      | cons x tl ih =>
        have hx := hxs x List.mem_cons_self
        have htl := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        simp only [ReversePublicFrontierTreeCm.rows, List.foldr_cons, TreeIO.pair_width,
          List.length_cons, Nat.add_mul, Nat.one_mul] at htl ⊢
        omega
    have h3 := hRowsW l.resident.probes.archive hArcFrameW
    have hMul : l.resident.probes.archive.length * (narFrmCap + 13) ≤
        l.resident.probes.archive.length * (narFrmCap + 20) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  intro p
  rcases p with ((privP | pubP) | (machP | u))
  · rcases privP with ((erP | sp) | filtP)
    · exact (hErMax erP).trans (by dsimp only [cap, inputMaxCapOf]; omega)
    · exact (hSigned sp).trans (by dsimp only [cap, inputMaxCapOf]; omega)
    · change (CompletedPrivatePrefixCm.bank [] [] [] 0 [] filtP).length ≤ cap
      cases filtP <;> exact Nat.le_trans (m := 10) (by decide) h10
  · cases pubP <;> (change ([] : List Cell).length ≤ cap; simp)
  · rcases machP with (regP | workP)
    · change (BitTape.Packing.Queue.place l.context [] [] regP).length ≤ cap
      rw [hCtx]
      cases regP <;> exact Nat.le_trans (m := 10) (by decide) h10
    · rcases workP with (cbP | bArch)
      · rcases cbP with (mp | uNar)
        · rcases mp with (rp | (pp | bTmp))
          · rcases rp with (baseP | (pp2 | uOrig))
            · rcases baseP with (erP2 | pg)
              · exact (hErMax erP2).trans (by dsimp only [cap, inputMaxCapOf]; omega)
              · rcases pg with ((wp1 | wp2) | bWide)
                · change (Walk.place [] l.resident.aux [] wp1).length ≤ cap
                  rw [hAux]
                  cases wp1 <;> exact Nat.le_trans (m := 10) (by decide) h10
                · cases wp2 <;> (change ([] : List Cell).length ≤ cap; simp)
                · cases bWide
                  · change (OrderedPhysicalPeelCm.frames atomTree l.resident.wide).length ≤ cap
                    dsimp only [cap, inputMaxCapOf]; omega
                  · change ([] : List Cell).length ≤ cap; simp
            · change (Pair.setup [] [] [] [.bit true] pp2).length ≤ cap
              cases pp2 <;> exact Nat.le_trans (m := 10) (by decide) h10
            · cases uOrig; change ([] : List Cell).length ≤ cap; simp
          · change (Pair.setup [] [] [] [.bit true] pp).length ≤ cap
            cases pp <;> exact Nat.le_trans (m := 10) (by decide) h10
          · cases bTmp
            · change (tape l.resident.probes.tree).length ≤ cap
              rw [TreeIO.tape_len]
              exact hProbesTreeW.trans (by dsimp only [cap, inputMaxCapOf]; omega)
            · change ([] : List Cell).length ≤ cap; simp
        · cases uNar
          change (OrderedPhysicalPeelCm.frames atomTree l.resident.narrow).length ≤ cap
          dsimp only [cap, inputMaxCapOf]; omega
      · cases bArch <;> (change ([] : List Cell).length ≤ cap; simp)
  · cases u; change ([] : List Cell).length ≤ cap; simp

/-! ### Section 3.3. `concreteRoomRules` & `concreteRoomRules_fits_and_le` -/

def multiMaxRoom : ℕ → List Multi → ℕ
  | _, [] => 0
  | i, r :: rest => max (ReachedNarrowMultiRuleFramesCm.Item.mk i r).room
      (multiMaxRoom (i + r.archives.length) rest)

def slotMaxRoom (n : ℕ) : ℕ :=
  (List.range (n + 2)).foldr (fun j acc =>
    max acc (max (CofinalRecipeSlotFramesCm.fee j)
      (max (width (num j)) (max (width (num (j + 1)))
        (Packing.segment (CofinalRecipeSlotFramesCm.slot j)).length)))) 0

def concreteRoomRules (rowsGrp : List T) (accLen rowCount : ℕ) (ms : List Multi) : ℕ :=
  max (rowsGrp.foldr (fun y acc => max acc (width (NarrowAcceptedOrdinalCm.raw y))) 0)
    (max (slotMaxRoom accLen) (multiMaxRoom rowCount ms))

private theorem arith_mono_s3 {a b : ℕ} (h : a ≤ b) :
    BitYReconstructEncounter.arith a ≤ BitYReconstructEncounter.arith b := by
  unfold BitYReconstructEncounter.arith
  have h1 := Nat.mul_le_mul (show a + 2 ≤ b + 2 by omega) (show 64 * (a + 2) + 60 ≤ 64 * (b + 2) + 60 by omega)
  omega

private theorem arith_le_70_sq {B : ℕ} (hB : 200 ≤ B) :
    BitYReconstructEncounter.arith B ≤ 70 * B ^ 2 := by
  unfold BitYReconstructEncounter.arith
  nlinarith

private theorem factor_elem_sizes_le_of_archive (a : BandArchiveRationalParityCm.Archive) {B : ℕ}
    (hTree : width a.tree ≤ B) :
    ∀ f ∈ a.rational.factors, f.1.size ≤ B ∧ f.2.size ≤ B := by
  unfold BandArchiveRationalParityCm.Archive.tree BandCandidateArchiveCm.row
    BandArchiveRationalParityCm.Archive.metadata at hTree
  simp only [TreeIO.pair_width] at hTree
  have hFacW : width (BitYPrivate.factorsTree a.rational.factors) ≤ B := by omega
  intro f hf
  have hFW := ((factorsTree_len_and_width a.rational.factors).2 f hf).trans hFacW
  change width (T.pair (num f.1) (num f.2)) ≤ B at hFW
  rw [TreeIO.pair_width] at hFW
  have h1 := width_num_ge_size f.1
  have h2 := width_num_ge_size f.2
  exact ⟨by omega, by omega⟩

private theorem primeFee_one_le_of_archive (a : BandArchiveRationalParityCm.Archive) {B : ℕ}
    (hB : 200 ≤ B) (hTree : width a.tree ≤ B) :
    InitialMainSignedRowCm.primeFee 1 a.rational.factors ≤
      a.rational.factors.length * (2 * BitYReconstructEncounter.arith B + 85) + 8 := by
  have hSizes := factor_elem_sizes_le_of_archive a hTree
  have h1Sz : (1 : ℕ).size ≤ B := by
    have : (1 : ℕ).size = 1 := by decide
    omega
  have go : ∀ fs : SmallPart.Factors, (∀ f ∈ fs, f.1.size ≤ B ∧ f.2.size ≤ B) →
      InitialMainSignedRowCm.primeFee 1 fs ≤ fs.length * (2 * BitYReconstructEncounter.arith B + 85) + 8 := by
    intro fs hfs
    induction fs with
    | nil => simp [InitialMainSignedRowCm.primeFee]
    | cons f tl ih =>
      have hf := hfs f List.mem_cons_self
      have htl := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
      have ha1 := arith_mono_s3 hf.1
      have ha2 := arith_mono_s3 (max_le h1Sz hf.2)
      simp only [InitialMainSignedRowCm.primeFee, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  exact go a.rational.factors hSizes

private theorem wordsFee_le_of_archives (xs : List BandArchiveRationalParityCm.Archive)
    (i B : ℕ) (hB : 200 ≤ B)
    (hISz : ∀ k, k < xs.length → (i + k).size ≤ B)
    (hArch : ∀ a ∈ xs, width a.tree ≤ B ∧ a.field.size ≤ B) :
    ReachedNarrowMultiRuleFramesCm.wordsFee i xs ≤
      xs.length * (B * (2 * BitYReconstructEncounter.arith B + 85) +
        BitYReconstructEncounter.arith B + 15 * B + 271) + 8 := by
  induction xs generalizing i with
  | nil => simp [ReachedNarrowMultiRuleFramesCm.wordsFee]
  | cons a tl ih =>
    have ha := hArch a List.mem_cons_self
    have hRatLen : a.rational.factors.length ≤ B := (archive_tree_sub_bounds a ha.1).2.1
    have hPF := (primeFee_one_le_of_archive a hB ha.1).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hRatLen) 8)
    have hWF : InitialMainSignedRowCm.wordFee a.field 1 [Wave3GCRTArchiveCorrection.atom a] ≤
        B * (2 * BitYReconstructEncounter.arith B + 85) + BitYReconstructEncounter.arith B + 156 := by
      simp only [InitialMainSignedRowCm.wordFee]
      have hAF := arith_mono_s3 ha.2
      change 8 + InitialMainSignedRowCm.primeFee 1 a.rational.factors +
        BitYReconstructEncounter.arith a.field.size + 140 ≤ _
      omega
    have hI0 : i.size ≤ B := by
      have := hISz 0 (by simp)
      simpa using this
    have hTl := ih (i + 1)
      (fun k hk => by
        have := hISz (k + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
      (fun b hb => hArch b (List.mem_cons_of_mem _ hb))
    simp only [ReachedNarrowMultiRuleFramesCm.wordsFee, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem narrow_words_len_and_entry_width_le
    (xs : List BandArchiveRationalParityCm.Archive) (i B : ℕ) (hB : 200 ≤ B)
    (hISz : ∀ k, k < xs.length → (i + k).size ≤ B)
    (hArch : ∀ a ∈ xs, width a.tree ≤ B ∧ a.field.size ≤ B) :
    (NarrowOddRuleWordsCm.words i xs).length ≤ xs.length * (B + 3) ∧
    ∀ e ∈ NarrowOddRuleWordsCm.words i xs,
      width (PhysicalSignedPeelingCm.entryTree atomTree e) ≤ 36 * B + 220 := by
  induction xs generalizing i with
  | nil => simp [NarrowOddRuleWordsCm.words]
  | cons a tl ih =>
    have ha := hArch a List.mem_cons_self
    have hSub := archive_tree_sub_bounds a ha.1
    have hF := factor_elem_sizes_le_of_archive a ha.1
    have hI0 : i.size ≤ B := by simpa using hISz 0 (by simp)
    have hTl := ih (i + 1)
      (fun k hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hISz (k + 1) (by simp; omega))
      (fun b hb => hArch b (List.mem_cons_of_mem _ hb))
    have hTermsL : (InitialMainSignedRowCm.terms a.field i 1 (Wave3GCRTArchiveCorrection.atom a)).length ≤ B + 3 := by
      unfold InitialMainSignedRowCm.terms InitialMainSignedRowCm.factors
      simp only [List.length_cons, List.length_append, List.length_nil, List.length_map]
      have hEqRat : (Wave3GCRTArchiveCorrection.atom a).rational = a.rational.factors := rfl
      rw [hEqRat]
      have := hSub.2.1
      omega
    refine ⟨?_, ?_⟩
    · change (InitialMainSignedRowCm.terms a.field i 1 (Wave3GCRTArchiveCorrection.atom a) ++
        NarrowOddRuleWordsCm.words (i + 1) tl).length ≤ (tl.length + 1) * (B + 3)
      rw [List.length_append, Nat.add_mul, Nat.one_mul]
      have := hTl.1
      omega
    · intro e he
      change e ∈ InitialMainSignedRowCm.terms a.field i 1 (Wave3GCRTArchiveCorrection.atom a) ++
        NarrowOddRuleWordsCm.words (i + 1) tl at he
      rcases List.mem_append.mp he with hHd | hRest
      · have hEW := entryTree_width_le_l atomTree (2 * B + 10) (9 * B + 30) (B + 2) e
        have hArMax : max (16 * (2 * B + 10) + 40) (9 * B + 30 + 5) + 4 * (B + 2) + 12 ≤ 36 * B + 220 := by
          have : 9 * B + 35 ≤ 16 * (2 * B + 10) + 40 := by omega
          rw [max_eq_left this]; omega
        refine (hEW ?_ ?_ ?_ ?_ ?_).trans hArMax
        · intro k hk
          unfold InitialMainSignedRowCm.terms InitialMainSignedRowCm.factors at hHd
          rcases List.mem_cons.mp hHd with rfl | h1
          · injection hk with hkEq; subst hkEq
            have : (LiteralPublicRational.code .sign).size ≤ 4 := by decide
            omega
          · rcases List.mem_cons.mp h1 with rfl | h2
            · injection hk with hkEq; subst hkEq
              cases hAf : a.field with
              | zero =>
                have : (LiteralPublicRational.code (.denominator 0)).size ≤ 4 := by decide
                omega
              | succ n0 =>
                cases n0 with
                | zero =>
                  have : (LiteralPublicRational.code (.denominator (0 + 1))).size ≤ 4 := by decide
                  omega
                | succ n1 =>
                  have hCodeEq : LiteralPublicRational.code (.denominator (n1 + 2)) = Nat.pair 2 (n1 + 2) := rfl
                  rw [hCodeEq]
                  have h2sz : (2 : ℕ).size = 2 := by decide
                  have hAfSz : (n1 + 2).size ≤ B := hAf ▸ ha.2
                  have hMx : max (2 : ℕ).size (n1 + 2).size ≤ B := max_le (by omega) hAfSz
                  exact (nat_pair_size_le_l 2 (n1 + 2)).trans (by omega)
            · rcases List.mem_append.mp h2 with hFac | hAt
              · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hFac
                injection hk with hkEq; subst hkEq
                have hCodeEq : LiteralPublicRational.code (.prime f.1) = Nat.pair 1 f.1 := rfl
                rw [hCodeEq]
                have h1sz : (1 : ℕ).size = 1 := by decide
                have hf1 : f.1.size ≤ B := (hF f hf).1
                have hMx : max (1 : ℕ).size f.1.size ≤ B := max_le (by omega) hf1
                exact (nat_pair_size_le_l 1 f.1).trans (by omega)
              · rw [List.mem_singleton.mp hAt] at hk; simp at hk
        · intro p hp
          unfold InitialMainSignedRowCm.terms InitialMainSignedRowCm.factors at hHd
          rcases List.mem_cons.mp hHd with rfl | h1
          · simp at hp
          · rcases List.mem_cons.mp h1 with rfl | h2
            · simp at hp
            · rcases List.mem_append.mp h2 with hFac | hAt
              · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hFac
                have hpEq : f.1 = p := by simpa using hp
                subst hpEq
                have := (hF f hf).1
                omega
              · rw [List.mem_singleton.mp hAt] at hp; simp at hp
        · intro j hj
          unfold InitialMainSignedRowCm.terms InitialMainSignedRowCm.factors at hHd
          rcases List.mem_cons.mp hHd with rfl | h1
          · simp at hj
          · rcases List.mem_cons.mp h1 with rfl | h2
            · have hjEq : a.field = j := by simpa using hj
              subst hjEq; have := ha.2; omega
            · rcases List.mem_append.mp h2 with hFac | hAt
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hFac; simp at hj
              · rw [List.mem_singleton.mp hAt] at hj; simp at hj
        · intro sa hsa
          unfold InitialMainSignedRowCm.terms InitialMainSignedRowCm.factors at hHd
          rcases List.mem_cons.mp hHd with rfl | h1
          · simp at hsa
          · rcases List.mem_cons.mp h1 with rfl | h2
            · simp at hsa
            · rcases List.mem_append.mp h2 with hFac | hAt
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hFac; simp at hsa
              · rw [List.mem_singleton.mp hAt] at hsa
                have hsaEq : (⟨a.field, i, Wave3GCRTArchiveCorrection.atom a⟩ : StampedAtom) = sa :=
                  Sum.inr.inj hsa
                subst hsaEq
                unfold atomTree
                simp only [TreeIO.pair_width]
                have hW1 := BitTape.Genus.width_num a.field
                have hW2 := BitTape.Genus.width_num i
                have hW3 := hSub.1
                omega
        · unfold InitialMainSignedRowCm.terms InitialMainSignedRowCm.factors at hHd
          rcases List.mem_cons.mp hHd with rfl | h1
          · dsimp only
            have : (((1 : ℕ) : ℤ).natAbs).size = 1 := by decide
            omega
          · rcases List.mem_cons.mp h1 with rfl | h2
            · dsimp only
              have : (((1 : ℕ) : ℤ).natAbs).size = 1 := by decide
              omega
            · rcases List.mem_append.mp h2 with hFac | hAt
              · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hFac
                dsimp only
                have hAbs : (((1 : ℕ) : ℤ) * -(f.2 : ℤ)).natAbs = f.2 := by simp
                rw [hAbs]
                have hfMem : f ∈ a.rational.factors := hf
                have := (hF f hfMem).2
                omega
              · rw [List.mem_singleton.mp hAt]
                dsimp only
                have : (((1 : ℕ) : ℤ).natAbs).size = 1 := by decide
                omega
      · exact hTl.2 e hRest

theorem concreteRoomRules_fits_and_le
    (rowsGrp : List T) (accLen rowCount : ℕ) (ms : List Multi) :
    let roomRules := concreteRoomRules rowsGrp accLen rowCount ms
    (∀ r ∈ rowsGrp, width (NarrowAcceptedOrdinalCm.raw r) ≤ roomRules) ∧
    (∀ j, 1 ≤ j → j ≤ 1 + accLen → CofinalRecipeSlotFramesCm.numeric roomRules j) ∧
    ReachedNarrowMultiRuleFramesCm.Fits roomRules rowCount ms ∧
    (∀ B : ℕ, 200 ≤ B →
      rowsGrp.foldr (fun y acc => max acc (width (NarrowAcceptedOrdinalCm.raw y))) 0 ≤ B →
      (accLen + 2).size ≤ B →
      (rowCount + ReachedNarrowMultiRuleFramesCm.count ms).size ≤ B →
      (∀ m ∈ ms, m.source.parent.size ≤ B ∧ m.archives.length ≤ B ∧
        ∀ a ∈ m.archives, width a.tree ≤ B ∧ a.field.size ≤ B) →
      roomRules ≤ B ^ 5) := by
  intro roomRules
  have hFoldMem : ∀ {α : Type} (f : α → ℕ) (xs : List α),
      ∀ x ∈ xs, f x ≤ xs.foldr (fun y acc => max acc (f y)) 0 := by
    intro α f xs
    induction xs with
    | nil => intro _ h; cases h
    | cons a tl ih =>
      intro x hx
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | htl
      · exact le_max_right _ _
      · exact (ih x htl).trans (le_max_left _ _)
  have hWidths : ∀ r ∈ rowsGrp, width (NarrowAcceptedOrdinalCm.raw r) ≤ roomRules := fun r hr =>
    (hFoldMem (fun y => width (NarrowAcceptedOrdinalCm.raw y)) rowsGrp r hr).trans (le_max_left _ _)
  have hFitSlots : ∀ j, 1 ≤ j → j ≤ 1 + accLen → CofinalRecipeSlotFramesCm.numeric roomRules j := by
    intro j _ hjHi
    have hMem : j ∈ List.range (accLen + 2) := List.mem_range.mpr (by omega)
    have hJLe : max (CofinalRecipeSlotFramesCm.fee j)
        (max (width (num j)) (max (width (num (j + 1)))
          (Packing.segment (CofinalRecipeSlotFramesCm.slot j)).length)) ≤ roomRules := by
      dsimp only [roomRules, concreteRoomRules, slotMaxRoom]
      exact (hFoldMem (fun j => max (CofinalRecipeSlotFramesCm.fee j)
        (max (width (num j)) (max (width (num (j + 1)))
          (Packing.segment (CofinalRecipeSlotFramesCm.slot j)).length)))
        (List.range (accLen + 2)) j hMem).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    exact ⟨(le_max_left _ _).trans hJLe,
      ((le_max_left _ _).trans (le_max_right _ _)).trans hJLe,
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hJLe,
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hJLe⟩
  have hFitsAux : ∀ (M0 idx : ℕ) (xs : List Multi),
      multiMaxRoom idx xs ≤ M0 → ReachedNarrowMultiRuleFramesCm.Fits M0 idx xs := by
    intro M0 idx xs
    induction xs generalizing idx with
    | nil => intro _; trivial
    | cons r tl ih =>
      intro hM0
      simp only [multiMaxRoom] at hM0
      exact ⟨(le_max_left _ _).trans hM0, ih (idx + r.archives.length) ((le_max_right _ _).trans hM0)⟩
  have hFitRules : ReachedNarrowMultiRuleFramesCm.Fits roomRules rowCount ms :=
    hFitsAux roomRules rowCount ms ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨hWidths, hFitSlots, hFitRules, ?_⟩
  intro B hB hRowsFold hAccSz hOrdSz hMs
  have hB2 : 200 * B ≤ B ^ 2 := by nlinarith
  have hB3 : 200 * B ^ 2 ≤ B ^ 3 := by nlinarith
  have hB4 : 200 * B ^ 3 ≤ B ^ 4 := by nlinarith
  have hB5 : 200 * B ^ 4 ≤ B ^ 5 := by nlinarith
  have hB5GeB : B ≤ B ^ 5 := by nlinarith
  have hSlotLe : slotMaxRoom accLen ≤ B ^ 5 := by
    have hEach : ∀ j ∈ List.range (accLen + 2),
        max (CofinalRecipeSlotFramesCm.fee j)
          (max (width (num j)) (max (width (num (j + 1)))
            (Packing.segment (CofinalRecipeSlotFramesCm.slot j)).length)) ≤ B ^ 5 := by
      intro j hj
      have hjLt : j < accLen + 2 := List.mem_range.mp hj
      have hjSz : j.size ≤ B := (Nat.size_le_size (by omega : j ≤ accLen + 2)).trans hAccSz
      have hj1Sz : (j + 1).size ≤ B := (Nat.size_le_size (by omega : j + 1 ≤ accLen + 2)).trans hAccSz
      have hNJ : width (num j) ≤ 4 * B + 1 := (BitTape.Genus.width_num j).trans (by omega)
      have hNJ1 : width (num (j + 1)) ≤ 4 * B + 1 := (BitTape.Genus.width_num (j + 1)).trans (by omega)
      have hSlW : width (CofinalRecipeSlotFramesCm.slot j) ≤ 4 * B + 4 := by
        unfold CofinalRecipeSlotFramesCm.slot
        rw [TreeIO.pair_width]; have : width T.nil = 1 := rfl; omega
      have hSeg : (Packing.segment (CofinalRecipeSlotFramesCm.slot j)).length ≤ 4 * B + 5 := by
        simp only [Packing.segment, List.length_append, TreeIO.tape_len, List.length_singleton]
        omega
      have hFee : CofinalRecipeSlotFramesCm.fee j ≤ 500 * B + 700 := by
        unfold CofinalRecipeSlotFramesCm.fee; omega
      have h500 : 500 * B + 700 ≤ B ^ 5 := by nlinarith
      exact max_le (hFee.trans h500)
        (max_le (hNJ.trans (by omega))
          (max_le (hNJ1.trans (by omega)) (hSeg.trans (by omega))))
    have go : ∀ xs : List ℕ,
        (∀ j ∈ xs, max (CofinalRecipeSlotFramesCm.fee j)
          (max (width (num j)) (max (width (num (j + 1)))
            (Packing.segment (CofinalRecipeSlotFramesCm.slot j)).length)) ≤ B ^ 5) →
        xs.foldr (fun j acc =>
          max acc (max (CofinalRecipeSlotFramesCm.fee j)
            (max (width (num j)) (max (width (num (j + 1)))
              (Packing.segment (CofinalRecipeSlotFramesCm.slot j)).length)))) 0 ≤ B ^ 5 := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.foldr_cons]
        exact max_le (ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))) (hxs a List.mem_cons_self)
    exact go (List.range (accLen + 2)) hEach
  have hMultiLe : ∀ (idx : ℕ) (xs : List Multi),
      (idx + ReachedNarrowMultiRuleFramesCm.count xs).size ≤ B →
      (∀ m ∈ xs, m.source.parent.size ≤ B ∧ m.archives.length ≤ B ∧
        ∀ a ∈ m.archives, width a.tree ≤ B ∧ a.field.size ≤ B) →
      multiMaxRoom idx xs ≤ B ^ 5 := by
    intro idx xs
    induction xs generalizing idx with
    | nil => intros; simp [multiMaxRoom]
    | cons r tl ih =>
      intro hIdxB hXs
      have hr := hXs r List.mem_cons_self
      have hCountCons : ReachedNarrowMultiRuleFramesCm.count (r :: tl) =
          r.archives.length + ReachedNarrowMultiRuleFramesCm.count tl := by
        simp [ReachedNarrowMultiRuleFramesCm.count]
      have hTl := ih (idx + r.archives.length)
        (by rwa [Nat.add_assoc, ← hCountCons])
        (fun m hm => hXs m (List.mem_cons_of_mem _ hm))
      simp only [multiMaxRoom]
      refine max_le ?_ hTl
      -- Bound `(Item.mk idx r).room ≤ B ^ 5`
      have hIdxLe : idx + r.archives.length ≤ idx + ReachedNarrowMultiRuleFramesCm.count (r :: tl) := by
        rw [hCountCons]; omega
      have hISz : idx.size ≤ B :=
        (Nat.size_le_size ((Nat.le_add_right _ _).trans hIdxLe)).trans hIdxB
      have hNextSz : (idx + r.archives.length).size ≤ B :=
        (Nat.size_le_size hIdxLe).trans hIdxB
      have hStepSz : ∀ k, k < r.archives.length → (idx + k).size ≤ B := fun k hk =>
        (Nat.size_le_size ((by omega : idx + k ≤ idx + r.archives.length).trans hIdxLe)).trans hIdxB
      have hRawW : width (ReachedNarrowMultiRuleFramesCm.Item.mk idx r).raw ≤ B * (B + 1) + 4 * B + 3 := by
        change width (PrivateCompletionDictionaryCm.record r.certificate) ≤ _
        unfold PrivateCompletionDictionaryCm.record ReachedNarrowMultiRuleFramesCm.Multi.certificate
        dsimp only
        rw [TreeIO.pair_width]
        have hP : width (num r.source.parent) ≤ 4 * B + 1 :=
          (BitTape.Genus.width_num r.source.parent).trans (by have := hr.1; omega)
        have hLW : ∀ as : List BandArchiveRationalParityCm.Archive,
            (∀ a ∈ as, width a.tree ≤ B) →
            width (BitYPrivate.listTree BandArchiveRationalParityCm.Archive.tree as) ≤ as.length * (B + 1) + 1 := by
          intro as has
          induction as with
          | nil => simp [BitYPrivate.listTree]
          | cons a as' iha =>
            change width (.pair a.tree (BitYPrivate.listTree BandArchiveRationalParityCm.Archive.tree as')) ≤ _
            rw [TreeIO.pair_width, List.length_cons, Nat.add_mul, Nat.one_mul]
            have h1 := has a List.mem_cons_self
            have h2 := iha (fun b hb => has b (List.mem_cons_of_mem _ hb))
            omega
        have hL := (hLW r.archives (fun a ha => (hr.2.2 a ha).1)).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right (B + 1) hr.2.1) 1)
        omega
      have hCtxW : width (ReachedNarrowMultiRuleFramesCm.Item.mk idx r).ctx ≤ 4 * B + 1 :=
        (BitTape.Genus.width_num idx).trans (by omega)
      have hNextW : width (ReachedNarrowMultiRuleFramesCm.Item.mk idx r).next ≤ 4 * B + 1 :=
        (BitTape.Genus.width_num (idx + r.archives.length)).trans (by omega)
      obtain ⟨hWordsL, hWordsEW⟩ := narrow_words_len_and_entry_width_le r.archives idx B hB hStepSz hr.2.2
      have hTreeW : width (ReachedNarrowMultiRuleFramesCm.Item.mk idx r).tree ≤
          B * (B + 3) * (36 * B + 221) + 8 * B + 30 := by
        change width (OrderedPhysicalPeelCm.ruleTree atomTree (r.rule idx)) ≤ _
        unfold OrderedPhysicalPeelCm.ruleTree config ReachedNarrowMultiRuleFramesCm.Multi.rule
          NarrowOddRuleWordsCm.rule
        dsimp only
        rw [TreeIO.pair_width]
        have hKeyCodeSz : (LiteralPublicRational.code (.prime r.source.parent)).size ≤ 2 * B + 4 := by
          have hEq : LiteralPublicRational.code (.prime r.source.parent) = Nat.pair 1 r.source.parent := rfl
          rw [hEq]
          have h1sz : (1 : ℕ).size = 1 := by decide
          have hMx : max (1 : ℕ).size r.source.parent.size ≤ B := max_le (by omega) hr.1
          exact (nat_pair_size_le_l 1 r.source.parent).trans (by omega)
        have hKW : width (num (LiteralPublicRational.code (.prime r.source.parent))) ≤ 8 * B + 17 :=
          (BitTape.Genus.width_num _).trans (by omega)
        have hWW0 := wordTree_width_le_l atomTree (36 * B + 220)
          (NarrowOddRuleWordsCm.words idx r.archives) hWordsEW
        have hWL : (NarrowOddRuleWordsCm.words idx r.archives).length ≤ B * (B + 3) :=
          hWordsL.trans (Nat.mul_le_mul_right (B + 3) hr.2.1)
        have hWW : width (PhysicalSignedPeelingCm.wordTree atomTree
            (NarrowOddRuleWordsCm.words idx (r.source :: r.bulk))) ≤ B * (B + 3) * (36 * B + 221) + 1 :=
          hWW0.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hWL) 1)
        omega
      have hArithB := arith_le_70_sq hB
      have hRuleFee : ReachedNarrowMultiRuleFramesCm.ruleFee idx r ≤ 145 * B ^ 4 := by
        unfold ReachedNarrowMultiRuleFramesCm.ruleFee
        have hWF0 := (wordsFee_le_of_archives r.archives idx B hB hStepSz hr.2.2).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hr.2.1) 8)
        have hPSz := arith_mono_s3 hr.1
        nlinarith
      have hNextFee : ReachedNarrowMultiRuleFramesCm.nextFee idx r ≤ 1100 * B ^ 2 := by
        unfold ReachedNarrowMultiRuleFramesCm.nextFee BitYReconstructArchive.unitCost
        have hLSz : r.archives.length.size ≤ B :=
          (Nat.size_le.mpr Nat.lt_two_pow_self).trans hr.2.1
        have hLen : r.archives.length ≤ B := hr.2.1
        nlinarith
      unfold ReachedNarrowMultiRuleFramesCm.Item.room
      nlinarith
  exact max_le (hRowsFold.trans hB5GeB) (max_le hSlotLe (hMultiLe rowCount ms hOrdSz hMs))

end Wave3GConcreteGoldenMasterCloseFinalNeonTopSec3Cm
