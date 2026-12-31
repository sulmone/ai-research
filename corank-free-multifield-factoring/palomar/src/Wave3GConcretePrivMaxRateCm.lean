/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOversampleProductionObservedCm
public import CofinalIdealPrivatePrefixCm
public import CofinalPrivateSizeRatesCm
public import NumericPrivateExtractionCm
public import NumericPrivateOversampleEntryCm
public import NumericPrivateOversamplePaidHistoryCm
public import NumericPrivateOuterRateCm
public import NumericPrivateLocalWidthCm
public import PrivateAcquisitionCm
public import PrivateBootPreparationCm
public import ScheduledPrivateTraceCm
public import TenScreenNumericPriceCm
public import Wave3GConcretePublicBudgetRoomCm
public import Wave3GConcreteRunsFromLandingCm
import all NumericPrivateOversampleEntryCm
import all TenScreenScheduledSlotCm
import all CappedPrivateFirstBandCm
import all CofinalCappedSuccessfulMainCm
import all CompactSourceTemplateCm
import all TerminalExitCm

@[expose] public section

noncomputable section
namespace Wave3GConcretePrivMaxRateCm

open BitTape BitXCode BitYBackend Filter
open KalaiClassLaw (Reduced)
open FairStoppedSuffix FairStoppedSuffix.Reader
open CofinalPrivateHistoryPlanCm (History)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalSelectedNativePlanCm (knobs probe rest)
open NumericPrivateOversamplePaidHistoryCm (fitsQuery)
open PrivateArrayQuotaMountCm (raw target)
open PrivateOversamplePortsCm (ceiling)
open Wave3GPrivateTenCenteredVisit (rawRate)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 4500000

/-! ### 1. Screen-completed history archive stream bound -/

theorem screens_complete_stream_len
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} (large : 4 ≤ N) (seed : KalaiClassLaw.Reduced N) :
    ∀ {n : ℕ} (draws : Fin n → KalaiClassLaw.Reduced N)
      (hist h : CofinalPrivateHistoryPlanCm.History) (a after : List Bool),
      (CofinalIdealPrivatePrefixCm.screens rh cg seed draws hist).read a =
        some (.complete h, after) →
      (PrivateArchiveCapCm.stream h.rows).length ≤
        (PrivateArchiveCapCm.stream hist.rows).length +
          n * NumericPrivateOuterRateCm.recordBound N := by
  intro n
  induction n with
  | zero =>
    intro draws hist h a after hread
    simp only [CofinalIdealPrivatePrefixCm.screens, Reader.read] at hread
    cases hread
    simp
  | succ n ih =>
    intro draws hist h a after hread
    simp only [CofinalIdealPrivatePrefixCm.screens] at hread
    cases he : BitTape.Private.Endpoint.result seed (draws 0) with
    | factor d =>
      simp only [he, Reader.read] at hread
      cases hread
    | accepted row =>
      simp only [he] at hread
      by_cases positive : 0 < row.endpoint.a
      · simp only [dite_eq_left positive] at hread
        have hb := Reader.execute_bind (NumericPrivatePlanLawCm.screen rh cg row positive)
          (fun reply => CofinalIdealPrivatePrefixCm.screens rh cg seed
            (fun i => draws i.succ) (hist.record row reply)) a
        rw [hb] at hread
        cases hs : (NumericPrivatePlanLawCm.screen rh cg row positive).read a with
        | none => simp only [hs] at hread; cases hread
        | some p =>
          obtain ⟨reply, mid⟩ := p
          simp only [hs] at hread
          have hrec := ih (fun i => draws i.succ) (hist.record row reply) h mid after hread
          have hrows : (hist.record row reply).rows =
              hist.rows ++ (reply.map (ScheduledFullPrivateSlotCm.row row)).toList := rfl
          rw [hrows] at hrec
          cases reply with
          | none =>
            simp only [Option.map_none, Option.toList_none, List.append_nil] at hrec
            have hsucc : (n + 1) * NumericPrivateOuterRateCm.recordBound N =
                n * NumericPrivateOuterRateCm.recordBound N +
                  NumericPrivateOuterRateCm.recordBound N := by ring
            omega
          | some s =>
            have hseg : (PrivateArchiveCapCm.stream (hist.rows ++
                [ScheduledFullPrivateSlotCm.row row s])).length =
                (PrivateArchiveCapCm.stream hist.rows).length +
                  (BitTape.Packing.segment (PrivateArchiveCapCm.encode
                    (ScheduledFullPrivateSlotCm.row row s))).length := by
              simp only [PrivateArchiveCapCm.stream, BitTape.Packing.batch]
              rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.length_append]
            have hfit : row.endpoint.a ≤ N :=
              (NumericPrivateExtractionCm.endpoint_screen rh cg large he).1
            have hrep := NumericPrivateLocalWidthCm.parity_report_width
              (by omega : 0 < N) he s hfit
            have hmarker : TreeIO.width (.bit false) ≤ 3 := by decide
            have hbound : (BitTape.Packing.segment (PrivateArchiveCapCm.encode
                (ScheduledFullPrivateSlotCm.row row s))).length ≤
                NumericPrivateOuterRateCm.recordBound N := by
              simp only [BitTape.Packing.segment, List.length_append, TreeIO.tape_len,
                List.length_cons, List.length_nil, PrivateArchiveCapCm.encode,
                CorrectedPrivateSurveyCm.input, TreeIO.pair_width,
                NumericPrivateOuterRateCm.recordBound]
              omega
            dsimp only [Option.map, Option.toList] at hrec
            rw [hseg] at hrec
            have hsucc : (n + 1) * NumericPrivateOuterRateCm.recordBound N =
                n * NumericPrivateOuterRateCm.recordBound N +
                  NumericPrivateOuterRateCm.recordBound N := by ring
            omega
      · simp only [dite_eq_right positive, Reader.read] at hread
        cases hread

theorem screens_empty_stream_len
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} (large : 4 ≤ N) (seed : KalaiClassLaw.Reduced N) :
    ∀ {n : ℕ} (draws : Fin n → KalaiClassLaw.Reduced N)
      (h : CofinalPrivateHistoryPlanCm.History) (a after : List Bool),
      (CofinalIdealPrivatePrefixCm.screens rh cg seed draws
        CofinalPrivateHistoryPlanCm.empty).read a = some (.complete h, after) →
      (PrivateArchiveCapCm.stream h.rows).length ≤
        n * NumericPrivateOuterRateCm.recordBound N := by
  intro n draws h a after hread
  have hlen := screens_complete_stream_len rh cg large seed draws
    CofinalPrivateHistoryPlanCm.empty h a after hread
  have hempty : (PrivateArchiveCapCm.stream CofinalPrivateHistoryPlanCm.empty.rows).length = 0 := rfl
  rw [hempty, zero_add] at hlen
  exact hlen

/-! ### 2. Per-port bounds for `source` and `privateOut` -/

def sourceEnvelope (k N : ℕ) : ℕ :=
  N.size + 2 * k.size + 2 * (ScheduledNativeClockCm.cutoff k N).size + 16

theorem source_startMaxLen_le {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (privateRates : FixedCofinalParametersCm.Parameters) (k : ℕ) (pos : 0 < u * v) :
    Wave3GConcreteRunsFromLandingCm.startMaxLen
      (CofinalOversampleProductionObservedCm.source privateRates k pos) ≤
      sourceEnvelope k (u * v) := by
  unfold Wave3GConcreteRunsFromLandingCm.startMaxLen
    CofinalOversampleProductionObservedCm.source
    CofinalHistoryWinningLandingCm.source
    CofinalClockedBoundedCm.input
  rw [ScheduledNativeClockCm.generator_index]
  have hp : (ScheduledNativeClockCm.packedIndex k (u * v)).size =
      2 * k.size + (ScheduledNativeClockCm.cutoff k (u * v)).size + 2 := by
    simp [ScheduledNativeClockCm.packedIndex, BitYBatch.size_pack]
  dsimp only [FixedCofinalParametersCm.privateQuery]
  simp only [Compact.source, Compact.setup, Compact.bin_len, List.length_nil]
  unfold sourceEnvelope
  omega

def privEnvelope (column privateRates : FixedCofinalParametersCm.Parameters)
    (margin : ℚ) (k N : ℕ) : ℕ :=
  if pos : 0 < N then
    let q := fitsQuery privateRates N pos
    let c := ceiling q.val
    raw q.val * NumericPrivateOuterRateCm.recordBound N +
      c + c.size + (PrivateQuotaPortsCm.retained q.val).size +
      sourceEnvelope k N +
      TreeIO.width (PrivatePlanInputCm.saved q.val
        (knobs column margin) (probe column margin) (rest column margin)) +
      TreeIO.width (PrivateOversamplePortsCm.quotas q) +
      TreeIO.width (PrivateArrayQuotaMountCm.output q.val) +
      TreeIO.width (num N) +
      TreeIO.width (TenScreenNumericCm.schedule N) +
      12 * N.size + 4 * (raw q.val).size + 10050
  else 0

private theorem stream_take_drop_le (rows : List TenScreenPrivateParityCm.Row) (c : ℕ) :
    (PrivateArchiveCapCm.stream (rows.take c)).length ≤
      (PrivateArchiveCapCm.stream rows).length ∧
    (PrivateArchiveCapCm.stream (rows.drop c)).length ≤
      (PrivateArchiveCapCm.stream rows).length := by
  have hsplit : PrivateArchiveCapCm.stream (rows.take c ++ rows.drop c) =
      PrivateArchiveCapCm.stream (rows.take c) ++
        PrivateArchiveCapCm.stream (rows.drop c) :=
    List.flatMap_append
  rw [List.take_append_drop] at hsplit
  have hlen := congrArg List.length hsplit
  rw [List.length_append] at hlen
  omega

private theorem tally_len (m : ℕ) : (Arena.tally m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Cell.mark :: Arena.tally m).length = m + 1
    rw [List.length_cons, ih]

theorem privOut_port_len_le {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (column privateRates : FixedCofinalParametersCm.Parameters)
    (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (seed : Reduced (u * v)) (h : History)
    (hstream : (PrivateArchiveCapCm.stream h.rows).length ≤
      Wave3GPrivateTenCenteredVisit.raw (u * v) (B privateRates) (ζ privateRates) *
        NumericPrivateOuterRateCm.recordBound (u * v))
    (i : PlannedPrivateEntryCm.Tape) :
    (CofinalOversampleProductionObservedCm.privateOut column privateRates margin k pos seed h i).length ≤
      privEnvelope column privateRates margin k (u * v) := by
  let N := u * v
  let q := fitsQuery privateRates N pos
  let c := ceiling q.val
  have hraw : raw q.val =
      Wave3GPrivateTenCenteredVisit.raw N (B privateRates) (ζ privateRates) :=
    PrivateArrayQuotaMountCm.raw_eq q.val
  have hstream' : (PrivateArchiveCapCm.stream h.rows).length ≤
      raw q.val * NumericPrivateOuterRateCm.recordBound N := by
    rwa [hraw]
  obtain ⟨htake, hdrop⟩ := stream_take_drop_le h.rows c
  have hsrc := source_startMaxLen_le privateRates k pos
  have hmod : TreeIO.width (PrivateSharedBootCm.model
      (PrivatePlanInputCm.context (raw q.val)) PrivatePlanInputCm.caps seed) ≤
      12 * N.size + 4 * (raw q.val).size + 10000 :=
    NumericPrivateLocalWidthCm.frame_tree_width (raw q.val) seed
  have hnil : (TreeIO.tape .nil).length ≤ 10 := by
    rw [TreeIO.tape_len]; decide
  unfold privEnvelope
  rw [dite_eq_left pos]
  dsimp only [N, q, c] at hraw hstream' htake hdrop hmod ⊢
  rcases i with (((base | kept) | stack) | extra)
  · by_cases hnum : base = PrivateArchiveCapMountCm.numerical
    · subst base
      change (TreeIO.tape (PrivateOversamplePortsCm.quotas
        (fitsQuery privateRates (u * v) pos))).length ≤ _
      rw [TreeIO.tape_len]
      omega
    · by_cases hled : base = PrivateArchiveCapMountCm.ledger
      · subst base
        change (PrivateArchiveCapCm.stream
          (h.rows.take (ceiling (fitsQuery privateRates (u * v) pos).val))).reverse.length ≤ _
        rw [List.length_reverse]
        omega
      · have hlive : CofinalOversampleProductionObservedCm.privateOut
            column privateRates margin k pos seed h (Sum.inl (Sum.inl (Sum.inl base))) =
            NumericFullPrivateAcquisitionCm.finish (fitsQuery privateRates (u * v) pos).val
              (PrivatePlanInputCm.context (raw (fitsQuery privateRates (u * v) pos).val))
              PrivatePlanInputCm.caps seed h.last h.rows base := by
          unfold CofinalOversampleProductionObservedCm.privateOut
            NumericPrivateOversamplePaidHistoryCm.result
            NumericPrivateOversampleEntryCm.output
            NumericPrivateOversampleEntryCm.archiveBank
            NumericPrivateEntryCm.bank PrivateStationMountCm.bank
            PrivatePlanMountCm.bank PrivateArchiveCapMountCm.live
          simp [hnum, hled]
        rw [hlive]
        rcases base with ((port | p0) | (p1 | (sc | bcol)))
        · cases port with
          | boot =>
            change (TreeIO.tape (PrivateSharedBootCm.model
              (PrivatePlanInputCm.context (raw (fitsQuery privateRates (u * v) pos).val))
              PrivatePlanInputCm.caps seed)).length ≤ _
            rw [TreeIO.tape_len]
            omega
          | raw =>
            change (Compact.bin (raw (fitsQuery privateRates (u * v) pos).val)).length ≤ _
            rw [Compact.bin_len]
            omega
          | counter =>
            change ([] : List Cell).length ≤ _
            simp
          | temporary =>
            change ([] : List Cell).length ≤ _
            simp
          | jobs =>
            change ([] : List Cell).length ≤ _
            simp
        · cases p0 with
          | x => exact (hnum rfl).elim
          | arg =>
            change ([] : List Cell).length ≤ _
            simp
          | first =>
            change ([] : List Cell).length ≤ _
            simp
          | second =>
            change ([] : List Cell).length ≤ _
            simp
        · cases p1 with
          | x =>
            change ([] : List Cell).length ≤ _
            simp
          | arg =>
            change ([] : List Cell).length ≤ _
            simp
          | first =>
            change ([] : List Cell).length ≤ _
            simp
          | second =>
            change ([Cell.bit true] : List Cell).length ≤ _
            simp
        · rcases sc with (((p2 | b2) | p3) | ⟨⟩)
          · cases p2 with
            | x =>
              cases h.last
              · change (TreeIO.tape .nil).length ≤ _; omega
              · change ([] : List Cell).length ≤ _; simp
            | arg => change ([] : List Cell).length ≤ _; simp
            | first => change ([] : List Cell).length ≤ _; simp
            | second =>
              cases h.last
              · change ([] : List Cell).length ≤ _; simp
              · change ([Cell.bit true] : List Cell).length ≤ _; simp
          · cases b2
            · change (TreeIO.tape (TenScreenNumericCm.schedule (u * v))).length ≤ _
              rw [TreeIO.tape_len]; omega
            · change ([] : List Cell).length ≤ _; simp
          · cases p3 with
            | x => change ([] : List Cell).length ≤ _; simp
            | arg => change ([] : List Cell).length ≤ _; simp
            | first => change ([] : List Cell).length ≤ _; simp
            | second => change ([Cell.bit true] : List Cell).length ≤ _; simp
          · exact (hled rfl).elim
        · cases bcol
          · change ([] : List Cell).length ≤ _; simp
          · change (TreeIO.tape (num (u * v))).length ≤ _
            rw [TreeIO.tape_len]; omega
  · cases kept with
    | x =>
      change (TreeIO.tape (PrivatePlanInputCm.saved (fitsQuery privateRates (u * v) pos).val
        (knobs column margin) (probe column margin) (rest column margin))).length ≤ _
      rw [TreeIO.tape_len]
      omega
    | arg => change ([] : List Cell).length ≤ _; simp
    | first => change ([] : List Cell).length ≤ _; simp
    | second => change ([] : List Cell).length ≤ _; simp
  · have hstack : ((CofinalOversampleProductionObservedCm.source privateRates k pos) stack).length ≤
        Wave3GConcreteRunsFromLandingCm.startMaxLen
          (CofinalOversampleProductionObservedCm.source privateRates k pos) := by
      cases stack <;> simp [Wave3GConcreteRunsFromLandingCm.startMaxLen] <;> omega
    change ((CofinalOversampleProductionObservedCm.source privateRates k pos) stack).length ≤ _
    omega
  · cases extra with
    | argument => change ([] : List Cell).length ≤ _; simp
    | ceiling =>
      change (Compact.bin (ceiling (fitsQuery privateRates (u * v) pos).val)).length ≤ _
      rw [Compact.bin_len]; omega
    | minimum =>
      change (Compact.bin (PrivateQuotaPortsCm.retained
        (fitsQuery privateRates (u * v) pos).val)).length ≤ _
      rw [Compact.bin_len]; omega
    | tally =>
      change (Arena.tally (ceiling (fitsQuery privateRates (u * v) pos).val -
        h.rows.length)).length ≤ _
      rw [tally_len]; omega
    | chronological =>
      change (PrivateArchiveCapCm.stream
        (h.rows.drop (ceiling (fitsQuery privateRates (u * v) pos).val))).length ≤ _
      omega

theorem privMaxLen_le {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (column privateRates : FixedCofinalParametersCm.Parameters)
    (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (seed : Reduced (u * v)) (h : History)
    (hstream : (PrivateArchiveCapCm.stream h.rows).length ≤
      Wave3GPrivateTenCenteredVisit.raw (u * v) (B privateRates) (ζ privateRates) *
        NumericPrivateOuterRateCm.recordBound (u * v)) :
    Wave3GConcreteRunsFromLandingCm.privMaxLen
      (CofinalOversampleProductionObservedCm.privateOut column privateRates margin k pos seed h) ≤
      privEnvelope column privateRates margin k (u * v) :=
  Finset.sup_le fun i _ => privOut_port_len_le column privateRates margin k pos seed h hstream i

/-! ### 3. Asymptotic rates and eventual `publicBudget` fit -/

theorem sourceEnvelope_rate {X : ℕ → Type} (k : ℕ) :
    Rate (X := X) 0 (fun N _ => sourceEnvelope k N) := by
  have hcut : Rate (X := X) (BitYCutoffCm.coefficient (ScheduledNativeClockCm.gen k) : ℝ)
      (fun N _ => ScheduledNativeClockCm.cutoff k N) := by
    refine ⟨(BitYCutoffCm.coefficient_positive _).le, fun slack hs => ?_⟩
    filter_upwards [BitYCutoff.upper (BitYCutoffCm.f_pos (ScheduledNativeClockCm.gen k))
      (BitYCutoffCm.f_limit (ScheduledNativeClockCm.gen k)) (lt_add_of_pos_right _ hs)] with N hN
    exact fun _ => hN
  exact (((Rate.bits (X := X)).add (Rate.c (2 * k.size))).add
    ((Rate.c 2).left hcut.size)).add (Rate.c 16)

private theorem recordBound_rate0 {X : ℕ → Type} :
    Rate (X := X) 0 (fun N _ => NumericPrivateOuterRateCm.recordBound N) := by
  let b := Rate.bits (X := X)
  have h1 : Rate (X := X) 0 (fun N _ => 12 * N.size + 44) := ((Rate.c 12).left b).add (Rate.c 44)
  have h2a : Rate (X := X) 0 (fun N _ => (8 * N.size + 4) * N.size) := by
    have m := (((Rate.c 8).left b).add (Rate.c 4)).mul b
    rwa [zero_add] at m
  have h2 : Rate (X := X) 0 (fun N _ => (8 * N.size + 4) * N.size + 1) := h2a.add (Rate.c 1)
  have h3a : Rate (X := X) 0 (fun N _ => (N.size + 1) * (4 * (2 * N.size + 2) + 2)) := by
    have m := (b.add (Rate.c 1)).mul (((Rate.c 4).left (((Rate.c 2).left b).add (Rate.c 2))).add (Rate.c 2))
    rwa [zero_add] at m
  have h3 : Rate (X := X) 0 (fun N _ => 1 + (N.size + 1) * (4 * (2 * N.size + 2) + 2)) := (Rate.c 1).add h3a
  exact ((h1.add h2).add h3).add (Rate.c 7)

theorem privEnvelope_rate {X : ℕ → Type}
    (column privateRates : FixedCofinalParametersCm.Parameters)
    (margin : ℚ) (k : ℕ)
    (base : (19 / 20 : ℝ) ≤ B privateRates)
    (zp : (0 : ℝ) < ζ privateRates)
    (small : (ζ privateRates : ℝ) ≤ 1 / 4000) :
    Rate (X := X) (rawRate (B privateRates) (ζ privateRates) : ℝ)
      (fun N _ => privEnvelope column privateRates margin k N) := by
  have bp : (0 : ℝ) < B privateRates := (by norm_num : (0 : ℝ) < 19 / 20).trans_le base
  have rawPos : (0 : ℝ) < rawRate (B privateRates) (ζ privateRates) := by
    unfold rawRate; push_cast; linarith only [bp, zp]
  have ceilPos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by
    push_cast; linarith only [bp, zp]
  have ceilWider : ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) ≤
      (rawRate (B privateRates) (ζ privateRates) : ℝ) := by
    unfold rawRate; push_cast; linarith only [base, small]
  let pos1 : ∀ N : ℕ, X N → 0 < max N 1 := fun _ _ => by omega
  have rawR : Rate (X := X) (rawRate (B privateRates) (ζ privateRates) : ℝ)
      (fun N x => raw (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))) := by
    apply (RetimedMainFloorSharpRateCm.units_rate (X := X) rawPos).mono
    filter_upwards [eventually_ge_atTop 1] with N hN x
    rw [PrivateArrayQuotaMountCm.raw_eq]
    have hmax : max N 1 = N := Nat.max_eq_left hN
    simp only [hmax]
    exact le_rfl
  have targetR : Rate (X := X) (B privateRates : ℝ)
      (fun N x => target (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))) := by
    apply (((Rate.c 64).left (RetimedMainFloorSharpRateCm.units_rate (X := X) bp))).mono
    filter_upwards [eventually_ge_atTop 1] with N hN x
    change 64 * ScheduledThresholdCm.cutoff (max N 1)
      privateRates.base.numerator privateRates.base.denominator ≤ _
    rw [ScheduledThresholdCm.cutoff_eq _ _ _ privateRates.base.positive]
    have hmax : max N 1 = N := Nat.max_eq_left hN
    simp only [hmax]
    exact le_rfl
  have ceilR : Rate (X := X) ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ)
      (fun N x => ceiling (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))) := by
    apply (RetimedMainFloorSharpRateCm.units_rate (X := X) ceilPos).mono
    filter_upwards [eventually_ge_atTop 1] with N hN x
    rw [PrivateOversamplePortsCm.ceiling_eq]
    have hmax : max N 1 = N := Nat.max_eq_left hN
    simp only [hmax]
    exact le_rfl
  have recTerm : Rate (X := X) (rawRate (B privateRates) (ζ privateRates) : ℝ)
      (fun N x => raw (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x)) *
        NumericPrivateOuterRateCm.recordBound N) := by
    exact ((recordBound_rate0 (X := X)).left rawR).mono (Eventually.of_forall fun N x => by
      linarith)
  have savedR : Rate (X := X) 0
      (fun N x => TreeIO.width (PrivatePlanInputCm.saved
        (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))
        (knobs column margin) (probe column margin) (rest column margin))) := by
    let ref := CofinalPrivateSizeRatesCm.data privateRates
      (knobs column margin) (probe column margin) (rest column margin) k 0 1 (by decide)
    apply ((((Rate.c 4).left (Rate.bits (X := X))).add (Rate.c (TreeIO.width ref.plan + 10)))).mono
    filter_upwards [eventually_ge_atTop 1] with N hN x
    have hn := Genus.width_num (max N 1)
    have hp := TreeIO.pair_width (num (max N 1)) ref.plan
    have hplan : PlannedPrivateEntryCm.plan
        (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))
        (knobs column margin) (probe column margin) (rest column margin) = ref.plan := rfl
    change TreeIO.width (.pair (num (max N 1))
      (PlannedPrivateEntryCm.plan
        (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))
        (knobs column margin) (probe column margin) (rest column margin))) ≤ _
    rw [hplan]
    have hmax : max N 1 = N := Nat.max_eq_left hN
    rw [hmax] at hn hp
    rw [hmax]
    omega
  have quotasR : Rate (X := X) 0
      (fun N x => TreeIO.width (PrivateOversamplePortsCm.quotas
        (fitsQuery privateRates (max N 1) (pos1 N x)))) := by
    apply (((((Rate.c 4).left ceilR.size).add ((Rate.c 4).left targetR.size)).add (Rate.c 10))).mono
    exact Eventually.of_forall fun N x => by
      have hc := Genus.width_num (ceiling (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x)))
      have hr := Genus.width_num (PrivateQuotaPortsCm.retained
        (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x)))
      have hret : (PrivateQuotaPortsCm.retained
          (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))).size ≤
          (target (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))).size :=
        Nat.size_le_size (Nat.div_le_self _ _)
      have hp := TreeIO.pair_width
        (num (ceiling (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))))
        (num (PrivateQuotaPortsCm.retained
          (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))))
      change TreeIO.width (.pair
        (num (ceiling (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))))
        (num (PrivateQuotaPortsCm.retained
          (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))))) ≤ _
      omega
  have outR : Rate (X := X) 0
      (fun N x => TreeIO.width (PrivateArrayQuotaMountCm.output
        (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x)))) := by
    apply (((((Rate.c 4).left rawR.size).add ((Rate.c 4).left targetR.size)).add (Rate.c 10))).mono
    exact Eventually.of_forall fun N x => by
      have hr := Genus.width_num (raw (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x)))
      have ht := Genus.width_num (target (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x)))
      have hp := TreeIO.pair_width
        (num (raw (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))))
        (num (target (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))))
      change TreeIO.width (.pair
        (num (raw (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))))
        (num (target (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))))) ≤ _
      omega
  have schedR : Rate (X := X) 0
      (fun N _ => TreeIO.width (TenScreenNumericCm.schedule N)) := by
    obtain ⟨e, he⟩ := TenScreenNumericPriceCm.schedule_width
    exact (((Rate.bits (X := X)).add (Rate.c 2)).pow e).mono (Eventually.of_forall fun N _ => he N)
  have numNR : Rate (X := X) 0 (fun N _ => TreeIO.width (num N)) :=
    (((Rate.c 4).left (Rate.bits (X := X))).add (Rate.c 2)).mono
      (Eventually.of_forall fun N _ => by have := Genus.width_num N; omega)
  have retSizeR : Rate (X := X) 0
      (fun N x => (PrivateQuotaPortsCm.retained
        (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))).size) :=
    targetR.size.mono (Eventually.of_forall fun N x =>
      Nat.size_le_size (Nat.div_le_self _ _))
  have tail0 : Rate (X := X) 0
      (fun N x =>
        (ceiling (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))).size +
        (PrivateQuotaPortsCm.retained
          (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))).size +
        sourceEnvelope k N +
        TreeIO.width (PrivatePlanInputCm.saved
          (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))
          (knobs column margin) (probe column margin) (rest column margin)) +
        TreeIO.width (PrivateOversamplePortsCm.quotas
          (fitsQuery privateRates (max N 1) (pos1 N x))) +
        TreeIO.width (PrivateArrayQuotaMountCm.output
          (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))) +
        TreeIO.width (num N) +
        TreeIO.width (TenScreenNumericCm.schedule N) +
        12 * N.size +
        4 * (raw (FixedCofinalParametersCm.privateQuery privateRates (max N 1) (pos1 N x))).size +
        10050) :=
    ((((((((((ceilR.size.add retSizeR).add (sourceEnvelope_rate k)).add savedR).add quotasR).add
      outR).add numNR).add schedR).add ((Rate.c 12).left (Rate.bits (X := X)))).add
      ((Rate.c 4).left rawR.size)).add (Rate.c 10050))
  have combined := (recTerm.add (ceilR.widen ceilWider)).add (tail0.widen rawPos.le)
  apply combined.mono
  filter_upwards [eventually_ge_atTop 1] with N hN x
  have hpos : 0 < N := by omega
  have hmax : max N 1 = N := Nat.max_eq_left hN
  unfold privEnvelope
  rw [dite_eq_left hpos]
  dsimp only [fitsQuery]
  simp only [hmax]
  omega

theorem eventual_landingBill_fits_publicBudget
    {X : ℕ → Type} {b : ℝ}
    (column privateRates : FixedCofinalParametersCm.Parameters)
    (margin : ℚ) (k : ℕ)
    (wStages : BitYBackend.Cost X)
    (hwRate : BitYBackend.Rate b wStages)
    (hbStrict : b < CofinalScheduledWinsCm.coefficient k)
    (base : (19 / 20 : ℝ) ≤ B privateRates)
    (zp : (0 : ℝ) < ζ privateRates)
    (small : (ζ privateRates : ℝ) ≤ 1 / 4000)
    (hprivClock : 2 * (B privateRates : ℝ) < CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      Wave3GConcreteRunsFromLandingCm.landingBill N
        (sourceEnvelope k N) (privEnvelope column privateRates margin k N) (wStages N x) ≤
        CofinalScheduleBudgetSplitCm.publicBudget k N := by
  have hrawLt : (rawRate (B privateRates) (ζ privateRates) : ℝ) < 2 * (B privateRates : ℝ) := by
    unfold rawRate; push_cast; linarith only [base, small]
  let bMax := max b (rawRate (B privateRates) (ζ privateRates) : ℝ)
  have hbMaxLt : bMax < CofinalScheduledWinsCm.coefficient k :=
    max_lt hbStrict (hrawLt.trans hprivClock)
  have hbp : (0 : ℝ) < B privateRates := (by norm_num : (0 : ℝ) < 19 / 20).trans_le base
  have hbMaxNonneg : 0 ≤ bMax :=
    le_trans (by unfold rawRate; push_cast; linarith only [hbp, zp]) (le_max_right _ _)
  let b1 := Rate.bits (X := X)
  have hpoly : Rate (X := X) 0 (fun N _ => 20 * (N.size + 1) ^ 2 + 20 * N.size + 200) :=
    (((Rate.c 20).left ((b1.add (Rate.c 1)).pow 2)).add ((Rate.c 20).left b1)).add (Rate.c 200)
  have htotRate : Rate (X := X) bMax
      (fun N x => Wave3GConcreteRunsFromLandingCm.landingBill N
        (sourceEnvelope k N) (privEnvelope column privateRates margin k N) (wStages N x)) :=
    ((((((Rate.c 2).left (hwRate.widen (le_max_left _ _))).add
      ((sourceEnvelope_rate (X := X) k).widen hbMaxNonneg)).add
      ((privEnvelope_rate (X := X) column privateRates margin k base zp small).widen
        (le_max_right _ _))).add (hpoly.widen hbMaxNonneg))).mono
      (Eventually.of_forall fun N x => by
        unfold Wave3GConcreteRunsFromLandingCm.landingBill; omega)
  filter_upwards [Wave3GConcretePublicBudgetRoomCm.cost_fits_publicBudget_16 k _ htotRate hbMaxLt]
    with N hN x
  have h16 := hN x
  omega

end Wave3GConcretePrivMaxRateCm

#print axioms Wave3GConcretePrivMaxRateCm.screens_complete_stream_len
#print axioms Wave3GConcretePrivMaxRateCm.screens_empty_stream_len
#print axioms Wave3GConcretePrivMaxRateCm.source_startMaxLen_le
#print axioms Wave3GConcretePrivMaxRateCm.privOut_port_len_le
#print axioms Wave3GConcretePrivMaxRateCm.privMaxLen_le
#print axioms Wave3GConcretePrivMaxRateCm.sourceEnvelope_rate
#print axioms Wave3GConcretePrivMaxRateCm.privEnvelope_rate
#print axioms Wave3GConcretePrivMaxRateCm.eventual_landingBill_fits_publicBudget
