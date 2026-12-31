/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalActualOddColumnSupportCm
public import Batteries.Tactic.OpenPrivate
import all CofinalResidualColumnCountCm

@[expose] public section

/-! Charge the ranked columns of the actual expanded sparse ledger,
and apply the split private quota to the resulting finite count. -/
noncomputable section
namespace CofinalActualOddRankSurplusCm

open BitTape Finset Filter Polynomial
open BitYBackend (Rate Cost)
open LatePrivateCutoffs (units)
open AuxiliaryPrintedScales (alphabet)
open PrivateMixedDriverTailCm (Ledger)
open CofinalActualOddColumnSupportCm (Fields RowEvidence)
open CofinalSparseTerminalCoverCm (ideals rational)
open CofinalFormedSparseQuotaCm (Cover Quota ranked)
open CofinalResidualColumnCountCm (extra)
open CofinalTypedTerminalAtomCm (Corrected)
open CofinalMultiRuleColumnWeightCm (Run)
open ReachedNarrowMultiRuleFramesCm (Multi rules)
open private prime_count from CofinalResidualColumnCountCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9400000
set_option synthInstance.maxSize 176000

def terminalExtras (F : Fields) :=
  F.main.probes+(F.main.poly.natDegree+1)*F.main.bad.natAbs.size+1+
  (F.wide.probes+(F.wide.poly.natDegree+1)*F.wide.bad.natAbs.size+1)

structure Limits (F : Fields) where
  degree : ℕ
  badBits : ℕ
  probeCount : ℕ
  degree_le : ∀ i∈F.narrowFields,(F.narrowField i).poly.natDegree ≤ degree
  bad_le : ∀ i∈F.narrowFields,(F.narrowField i).bad.natAbs.size ≤ badBits
  probe_le : ∀ i∈F.narrowFields,(F.narrowField i).probes ≤ probeCount

def localRoom {F : Fields} (L : Limits F) (A : ℕ) :=
  L.degree*A+(L.probeCount+(L.degree+1)*L.badBits+1)

def budget (F : Fields) (L : Limits F) (A : ℕ) :=
  2+terminalExtras F+F.narrowFields.card*localRoom L A

/-- One entry per accepted physical field is enough. Groups and report
multiplicities do not increase the number of distinct field IDs. -/
theorem field_count {G : Type} (F : Fields) (kept : List G) (fieldID : G→ℕ)
    (covered : ∀ i∈F.narrowFields,∃ r∈kept,fieldID r=i) :
    F.narrowFields.card ≤ kept.length := by
  have subset : F.narrowFields⊆(kept.map fieldID).toFinset := by
    intro i seen
    exact List.mem_toFinset.mpr (List.mem_map.mpr (covered i seen))
  exact (Finset.card_le_card subset).trans (by simpa only [List.length_map] using (List.toFinset_card_le (kept.map fieldID)))

private theorem narrow_room (F : Fields) (L : Limits F) (A i : ℕ) (present : i∈F.narrowFields) :
    (F.auxiliary A i).card ≤ localRoom L A := by
  let g := F.narrowField i
  have actual := CofinalResidualColumnCountCm.narrow_count i g.poly g.bad A g.probes g.badNonzero
  apply actual.trans
  have degree : g.poly.natDegree ≤ L.degree := L.degree_le i present
  have bad : g.bad.natAbs.size ≤ L.badBits := L.bad_le i present
  have probe : g.probes ≤ L.probeCount := L.probe_le i present
  exact Nat.add_le_add (Nat.mul_le_mul_right A degree)
    (Nat.add_le_add_right (Nat.add_le_add probe (Nat.mul_le_mul (Nat.add_le_add_right degree 1) bad)) 1)

theorem other_count (F : Fields) (L : Limits F) (A : ℕ) :
    (F.other A).card ≤ budget F L A := by
  have main := CofinalResidualColumnCountCm.extra_count 0 F.main.poly F.main.bad
    F.main.probes F.main.badNonzero
  have wide := CofinalResidualColumnCountCm.extra_count 1 F.wide.poly F.wide.bad
    F.wide.probes F.wide.badNonzero
  have total := CofinalResidualColumnCountCm.residual_count (F.fixed 0) (F.fixed 1)
    F.narrowFields (F.auxiliary A) (localRoom L A) (fun i h=>narrow_room F L A i h)
  change (F.other A).card≤2+(F.fixed 0).card+(F.fixed 1).card+F.narrowFields.card*localRoom L A at total
  have first : (F.fixed 0).card ≤ _ := main
  have second : (F.fixed 1).card ≤ _ := wide
  unfold budget terminalExtras
  change (F.other A).card ≤ _
  omega

private theorem rational_count (Y : ℕ) : (rational Y).card ≤ Y :=
  (Finset.card_image_le.trans_eq (Nat.primesLE_card_eq_primeCounting Y)).trans (prime_count Y)

theorem count {N : ℕ} {column : ℚ} {δ wideDegree : ℝ}
    (l : Ledger N) (F : Fields) (L : Limits F) (A : ℕ)
    (book : Corrected l.resident.probes) (ms : List Multi)
    (mounted : Run l.resident.probes A l.resident.probes.base ms)
    (log : l.resident.narrow=rules l.resident.probes.base ms)
    (each : ∀ r∈l.retained,RowEvidence F (units column N) A r)
    (mainDegree : F.main.poly.natDegree ≤ ActualFieldDegree.degree δ N)
    (wideDegreeFit : F.wide.poly.natDegree ≤ ActualFieldDegree.degree wideDegree N) :
    ranked l.records ≤ CofinalColumnVolumeCm.terminal δ column N+
      CofinalColumnVolumeCm.terminal wideDegree column N+units column N+budget F L A := by
  let Y := units column N
  let c := CofinalActualOddColumnSupportCm.cover l F Y A book ms mounted log each
  have cap := CofinalFormedSparseQuotaCm.ranked_bound l.records c
  have main : c.main.card ≤ CofinalColumnVolumeCm.terminal δ column N := by
    change (ideals 0 F.main.poly Y).card ≤ _
    exact (CofinalSparseTerminalCoverCm.ideal_count 0 F.main.poly Y).trans
      (Nat.mul_le_mul_right (Nat.primeCounting Y) (mainDegree.trans (Nat.le_succ _)))
  have wide : c.wide.card ≤ CofinalColumnVolumeCm.terminal wideDegree column N := by
    change (ideals 1 F.wide.poly Y).card ≤ _
    exact (CofinalSparseTerminalCoverCm.ideal_count 1 F.wide.poly Y).trans
      (Nat.mul_le_mul_right (Nat.primeCounting Y) (wideDegreeFit.trans (Nat.le_succ _)))
  have other : c.residual.card ≤ Y+budget F L A :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (rational_count Y) (other_count F L A))
  omega

structure Binding {N : ℕ} (l : Ledger N) (F : Fields) (Y A : ℕ) where
  book : Corrected l.resident.probes
  certificates : List Multi
  actual : Run l.resident.probes A l.resident.probes.base certificates
  rulesRead : l.resident.narrow=rules l.resident.probes.base certificates
  rows : ∀ r∈l.retained,RowEvidence F Y A r

theorem budget_rate {X : ℕ→Type} {η δ : ℝ} {a : ℚ}
    (F : ∀ N,X N→Fields) (L : ∀ N x,Limits (F N x))
    (degreePos : 0<δ) (basePos : 0<(a:ℝ))
    (fields : Rate η (fun N x=>(F N x).narrowFields.card))
    (degree : Rate 0 (fun N x=>(L N x).degree))
    (bad : Rate 0 (fun N x=>(L N x).badBits))
    (probeCount : Rate 0 (fun N x=>(L N x).probeCount))
    (terminal : Rate 0 (fun N x=>terminalExtras (F N x))) :
    Rate (η+(a:ℝ)) (fun N x=>budget (F N x) (L N x) (alphabet δ a N)) := by
  exact CofinalResidualColumnCountCm.rate fields degree
    (CofinalSplitRankSurplusCm.alphabet_rate (X:=X) degreePos basePos) bad probeCount terminal
    (Filter.Eventually.of_forall (fun _ _=>le_rfl))

theorem native_eventual {X : ℕ→Type} {column privateBase a : ℚ} {δ wideDegree narrowDegree η : ℝ}
    (l : ∀ N,X N→Ledger N) (F : ∀ N,X N→Fields) (L : ∀ N x,Limits (F N x))
    (columnPos : 0<(column:ℝ)) (gap : (column:ℝ)<privateBase)
    (degreeMain : 0<δ) (degreeWide : 0<wideDegree) (degreeNarrow : 0<narrowDegree) (baseNarrow : 0<(a:ℝ))
    (fields : Rate η (fun N x=>(F N x).narrowFields.card))
    (degree : Rate 0 (fun N x=>(L N x).degree))
    (bad : Rate 0 (fun N x=>(L N x).badBits))
    (probeCount : Rate 0 (fun N x=>(L N x).probeCount))
    (terminal : Rate 0 (fun N x=>terminalExtras (F N x)))
    (reserve : η+(a:ℝ)<(privateBase:ℝ))
    (physical : ∀ᶠ N : ℕ in atTop,∀ x,Nonempty (Binding (l N x) (F N x)
      (units column N) (alphabet narrowDegree a N)))
    (main : ∀ᶠ N : ℕ in atTop,∀ x,(F N x).main.poly.natDegree ≤ ActualFieldDegree.degree δ N)
    (wide : ∀ᶠ N : ℕ in atTop,∀ x,(F N x).wide.poly.natDegree ≤ ActualFieldDegree.degree wideDegree N)
    (retained : ∀ᶠ N : ℕ in atTop,∀ x,32*units privateBase N≤(l N x).count) :
    ∀ᶠ N : ℕ in atTop,∀ x,Quota (l N x).records (l N x).count := by
  have rest := budget_rate F L degreeNarrow baseNarrow fields degree bad probeCount terminal
  have cover : ∀ᶠ N : ℕ in atTop,∀ x,ranked (l N x).records ≤
      CofinalColumnVolumeCm.terminal δ column N+CofinalColumnVolumeCm.terminal wideDegree column N+
        units column N+budget (F N x) (L N x) (alphabet narrowDegree a N) := by
    filter_upwards [physical,main,wide] with N accepted d₀ d₁
    intro x
    obtain ⟨same⟩ := accepted x
    exact count (l N x) (F N x) (L N x) _ same.book same.certificates same.actual
      same.rulesRead same.rows (d₀ x) (d₁ x)
  have surplus := CofinalSplitRankSurplusCm.retained columnPos gap degreeMain degreeWide
    rest reserve cover retained
  filter_upwards [surplus,retained] with N enough kept
  intro x
  have fits := (l N x).countFits
  have quota := kept x
  have one : 1 ≤ units privateBase N := Nat.pow_pos (by decide)
  exact ⟨by omega,fits,by omega,enough x⟩

end CofinalActualOddRankSurplusCm

#print axioms CofinalActualOddRankSurplusCm.count
#print axioms CofinalActualOddRankSurplusCm.native_eventual
