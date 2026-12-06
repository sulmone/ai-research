module

public import DLP.Space.HalfPieceMachinePoly
public import DLP.Space.ModeEvaluatorRuns
public import DLP.Space.FamilyCoefficients
public import DLP.Space.BoundedRuns
public import DLP.Space.PartitionSum

@[expose] public section

set_option maxHeartbeats 1500000

namespace DLP.Space

open Groundwork Groundwork.Prog Finset AppHalfPieces
open ClauseBound.Part hiding hOf
open GeneralPieces (ptn toPNats)
open GeneralPieces.Ring
open GeneralPieces.Pcs (isInt_tpow isInt_aFam)
open GeneralPieces.ThmHalfPieces (fa fb)
open ClauseBound.Inst.Half ClauseBound.Inst.Rec

/-- Validity of the fixed inputs of either factor at the Appendix B
partition width. -/
structure FactorValid (lam : ℕ) (a : FactorInput) : Prop where
  height : a.1.length = hOf lam
  counts : a.2.1 = partitionCounts (4 * a.1.length) (4 * a.1.length)
  monomialPos : ClauseBound.Boson.Pos a.2.2.2.2.1
  monomialWt : a.2.2.2.2.1.sum = a.1.length
  targetPos : ClauseBound.Boson.Pos a.2.2.2.2.2.1
  targetWt : a.2.2.2.2.2.1.sum ≤ 4 * a.1.length
  sourcePos : ClauseBound.Boson.Pos a.2.2.2.2.2.2
  sourceWt : a.2.2.2.2.2.2.sum ≤ 4 * a.1.length
  shift : |a.2.2.2.1| ≤ 3 * (a.1.length : ℤ)

private noncomputable def monomialValue (a : FactorInput) (ν : List ℕ) : ℤ :=
  (coef (ptn a.2.2.2.2.2.1)
    (opMon (toPNats ν) a.2.2.2.1 (tpow (ptn a.2.2.2.2.2.2)))).num

private theorem modeInput_runs :
    BoundedRuns (Stepped.mapIn (fun p : FactorInput × List ℕ => modeInput p.1 p.2) modeMachine)
      (fun lam p z => FactorValid lam p.1 ∧ ClauseBound.Boson.Pos p.2 ∧ p.2.sum ≤ p.1.1.length ∧
        z = monomialValue p.1 p.2) := by
  obtain ⟨c, r, hr, hrun⟩ := modeMachine_runs
  obtain ⟨C, hR⟩ := hr
  let R n := C * (n + 1) ^ C
  have hs : BoundedRuns modeMachine (fun lam a z =>
      (∀ n ∈ a.2.1, 0 < n ∧ n ≤ a.1.length) ∧ ClauseBound.Boson.Pos a.2.2.2.1 ∧
      ClauseBound.Boson.Pos a.2.2.2.2 ∧ a.2.2.2.1.sum ≤ 4 * hOf lam ∧ a.2.2.2.2.sum ≤ 4 * hOf lam ∧
      (a.2.2.2.2.sum : ℤ) + |a.2.2.1| ≤ a.1.length ∧
      z = (coef (ptn a.2.2.2.1) (opMon (toPNats a.2.1) a.2.2.1 (tpow (ptn a.2.2.2.2)))).num) := by
    refine ⟨c, R, (PB.mono_bound C).1, (PB.mono_bound C).2, ?_⟩
    rintro l hl a _ ⟨hm, hπ, hσ, hwπ, hwσ, hM, rfl⟩
    obtain ⟨z, h, e⟩ := hrun l hl a hm hπ hσ hwπ hwσ hM
    rw [← e, Rat.num_intCast]
    exact h.mono le_rfl (hR _)
  apply (hs.mapIn (modeInput_polyT PolyT.id'.fst PolyT.id'.snd)).mono
  rintro lam ⟨a, ν⟩ z ⟨ha, hν, hv, rfl⟩
  have hh := ha.height
  have hπ := ha.targetWt
  have hσ := ha.sourceWt
  have hs := ha.shift
  change ν.sum ≤ a.1.length at hv
  change a.1.length = hOf lam at hh
  change a.2.2.2.2.2.1.sum ≤ 4 * a.1.length at hπ
  change a.2.2.2.2.2.2.sum ≤ 4 * a.1.length at hσ
  change |a.2.2.2.1| ≤ 3 * (a.1.length : ℤ) at hs
  unfold modeInput
  simp only [List.length_replicate]
  exact ⟨fun n hn => ⟨hν n hn, by have := ListP.le_sum_of_mem hn; omega⟩,
    ha.targetPos, ha.sourcePos, by omega, by omega, by omega, rfl⟩

private theorem secondPost_eq (lam : ℕ) (a : FactorInput) (ha : FactorValid lam a) :
    ((factN a.1.length / zzF a.2.2.2.2.1 : ℕ) : ℤ) * monomialValue a a.2.2.2.2.1 =
      fb a.2.2.2.1 (ptn a.2.2.2.2.1) (ptn a.2.2.2.2.2.1) (ptn a.2.2.2.2.2.2) := by
  let ν := a.2.2.2.2.1
  let π := ptn a.2.2.2.2.2.1
  let σ := ptn a.2.2.2.2.2.2
  have hν : wt (ptn ν) = a.1.length :=
    (GeneralPieces.Half.wt_ptn ha.monomialPos).trans ha.monomialWt
  have hzz : zzF ν = zz (ptn ν) := by
    rw [zzF_eq, GeneralPieces.Half.zz_eq, GeneralPieces.Half.toN_ptn ha.monomialPos]
  have hp : (toPNats ν).Perm (ptn ν).toList :=
    Multiset.coe_eq_coe.mp ((Multiset.coe_toList (ptn ν)).symm)
  have hop : opMon (toPNats ν) a.2.2.2.1 (tpow σ) =
      opMon (ptn ν).toList a.2.2.2.1 (tpow σ) :=
    GeneralPieces.opFacts.perm _ _ _ _ hp
  have hcast : (monomialValue a ν : ℚ) = coef π (opMon (ptn ν).toList a.2.2.2.1 (tpow σ)) := by
    unfold monomialValue
    change (((coef π (opMon (toPNats ν) a.2.2.2.1 (tpow σ))).num : ℤ) : ℚ) = _
    rw [hop]
    exact GeneralPieces.ThmHalfPieces.cast_num_coef (isInt_opMon (isInt_tpow σ) _ _) _
  rw [fb_eq_monomial _ _ _ _ _ hcast, hν, ← hzz, factN_eq]

/-- A factor on the b side is computed within single-exponential time and
polynomial room. -/
theorem secondFactor_runs :
    BoundedRuns secondFactor (fun lam a z => FactorValid lam a ∧
      z = fb a.2.2.2.1 (ptn a.2.2.2.2.1) (ptn a.2.2.2.2.2.1) (ptn a.2.2.2.2.2.2)) := by
  obtain ⟨hm⟩ := modeMachine_poly
  let prep (a : FactorInput) := modeInput a a.2.2.2.2.1
  let post (p : FactorInput × ℤ) : ℤ :=
    ((factN p.1.1.length / zzF p.1.2.2.2.2.1 : ℕ) : ℤ) * p.2
  let L := Stepped.mapIn prep modeMachine
  let : IsPolyT L := IsPolyT.mapIn (modeInput_polyT PolyT.id' (by fun_prop))
  have hl : BoundedRuns L (fun lam a z => FactorValid lam a ∧ z = monomialValue a a.2.2.2.2.1) := by
    have h := modeInput_runs.mapIn (f := fun a : FactorInput => (a, a.2.2.2.2.1)) (by fun_prop)
    exact h.mono (fun _ _ _ e => ⟨e.1, e.1.monomialPos, e.1.monomialWt.le, e.2⟩)
  have hf : PolyT post := by
    have hF : PolyT fun p : FactorInput × ℤ => factN p.1.1.length :=
      factN_polyT (Unary.of_length PolyT.id'.fst.fst)
    have hz : PolyT fun p : FactorInput × ℤ => zzF p.1.2.2.2.2.1 :=
      zzF_polyT (by fun_prop)
    exact PolyT.mulZ (PolyT.natCast (hF.div hz)) PolyT.id'.snd
  exact (hl.bind (BoundedRuns.ofFun hf)).mono (by
    rintro lam a _ ⟨ha, rfl⟩
    exact ⟨_, ⟨ha, rfl⟩, secondPost_eq lam a ha⟩)

private theorem exp_partition_count :
    ∃ c, ∀ lam, 1 ≤ lam → ∀ w, w ≤ 4 * hOf lam →
      Partitions.p w ≤ 2 ^ (c * lam) ∧ w + 1 ≤ 2 ^ (c * lam) := by
  obtain ⟨B, C, hB⟩ := ClauseBound.Part.exists_bounds
  obtain ⟨c, hc⟩ := GeneralPieces.Bits.exists_Delta_le hB
  refine ⟨c, fun lam hlam w hw => ⟨?_, ?_⟩⟩
  · exact (Finset.single_le_sum (fun j _ => Nat.zero_le (Partitions.p j)) (mem_range.mpr (by omega))).trans
      (hc lam hlam)
  · have h1 : w + 1 ≤ 4 * hOf lam + 1 := by omega
    have h2 : 4 * hOf lam + 1 ≤ GeneralPieces.Sizes.Delta (hOf lam) := by
      unfold GeneralPieces.Sizes.Delta
      have hcount : (∑ _ ∈ range (4 * hOf lam + 1), (1 : ℕ)) = 4 * hOf lam + 1 := by simp
      exact hcount.ge.trans (sum_le_sum fun i _ => ClauseBound.Part.p_pos i)
    exact h1.trans (h2.trans (hc lam hlam))

private def firstValid (lam : ℕ) (q : FirstTermInput) : Prop :=
  1 ≤ lam ∧ FactorValid lam q.1.1 ∧ q.1.2 ≤ q.1.1.1.length ∧
    q.2 < countAt q.1.1.2.1 q.1.2 q.1.2

private theorem firstSelect_spec {lam : ℕ} {q : FirstTermInput} (h : firstValid lam q) :
    (firstSelect q).sum = q.1.2 ∧ ClauseBound.Boson.Pos (firstSelect q) := by
  obtain ⟨_, ha, hw, hj⟩ := h
  rw [ha.counts, countAt_partitionCounts (by omega) (by omega)] at hj
  have hs : firstSelect q ∈ partsOf q.1.2 := by
    unfold firstSelect
    rw [min_eq_left hw, ha.counts, partitionAt_eq (by omega) (by omega) hj,
      List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  exact ⟨(mem_partsOf.mp hs).1, (mem_partsOf.mp hs).2.1⟩

private noncomputable def firstTermValue (q : FirstTermInput) : ℤ :=
  let ν := firstSelect q
  let p := firstCoefficient (q, ν)
  firstFinish ((q, ν), (formProduct p).coeff (targetExponent p) * monomialValue q.1.1 ν)

private theorem homogeneousCoefficient_bounded (c : ℕ) :
    BoundedRuns homogeneousCoefficient (fun lam p z =>
      gridCount (targetExponent p) ≤ 2 ^ (c * lam) ∧
      z = (formProduct p).coeff (targetExponent p)) := by
  obtain ⟨R, hR, hm, hr⟩ := homogeneousCoefficient_runs
  refine ⟨c + 2, R, hR, hm, ?_⟩
  rintro lam hl p _ ⟨hp, rfl⟩
  refine (hr p).mono ?_ le_rfl
  have h4 : 4 ≤ (2 : ℕ) ^ (2 * lam) :=
    show 2 ^ 2 ≤ 2 ^ (2 * lam) from Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have h1 : 1 ≤ (2 : ℕ) ^ (c * lam) := Nat.one_le_two_pow
  rw [Nat.add_mul, pow_add]
  exact (show 2 * gridCount (targetExponent p) + 2 ≤ 2 ^ (c * lam) * 4 by omega).trans
    (Nat.mul_le_mul_left _ h4)

private theorem firstTerm_runs :
    BoundedRuns firstTerm (fun lam q z => firstValid lam q ∧ z = firstTermValue q) := by
  obtain ⟨c, hc⟩ := familyRadix_halfPieces_time
  obtain ⟨hcoef⟩ := homogeneousCoefficient_poly
  obtain ⟨hmode⟩ := modeMachine_poly
  let left := Stepped.mapIn firstCoefficient homogeneousCoefficient
  let right := Stepped.mapIn firstMode modeMachine
  let : IsPolyT left := IsPolyT.mapIn firstCoefficient_polyT
  let : IsPolyT right := IsPolyT.mapIn firstMode_polyT
  let : IsPolyT (Stepped.mul2 left right) := IsPolyT.mul2
  let : IsPolyT (Stepped.ofFun firstSelect) := IsPolyT.ofFun firstSelect_polyT
  have hL := (homogeneousCoefficient_bounded c).mapIn firstCoefficient_polyT
  have hR : BoundedRuns right (fun lam (p : FirstTermInput × List ℕ) z =>
      FactorValid lam p.1.1.1 ∧ ClauseBound.Boson.Pos p.2 ∧
        p.2.sum ≤ p.1.1.1.1.length ∧ z = monomialValue p.1.1.1 p.2) :=
    modeInput_runs.mapIn (f := fun p : FirstTermInput × List ℕ => (p.1.1.1, p.2)) (by fun_prop)
  have hsum := (BoundedRuns.ofFun firstSelect_polyT).bind
    ((hL.mul2 hR).bind (BoundedRuns.ofFun firstFinish_polyT))
  apply hsum.mono
  intro lam q z hq
  obtain ⟨hvalid, rfl⟩ := hq
  let ν := firstSelect q
  let p := firstCoefficient (q, ν)
  let x := (formProduct p).coeff (targetExponent p)
  let y := monomialValue q.1.1 ν
  obtain ⟨hw, hp⟩ := firstSelect_spec hvalid
  obtain ⟨hl, ha, hwcap, _⟩ := hvalid
  refine ⟨ν, rfl, x * y, ⟨x, y, ⟨?_, rfl⟩, ⟨ha, hp, hw.trans_le hwcap, rfl⟩, rfl⟩, rfl⟩
  change gridCount (targetExponent (encodeCoefficient _ _)) ≤ 2 ^ (c * lam)
  rw [encodeCoefficient_count]
  exact hc lam hl _ ν hp (by rw [hw, ← ha.height]; omega)

private noncomputable def aEntry (a : FactorInput) (ν : Ptn) : ℤ :=
  (coef ν (aFam (ptn a.2.2.2.2.1))).num

private noncomputable def monomialEntry (a : FactorInput) (ν : Ptn) : ℤ :=
  (coef (ptn a.2.2.2.2.2.1)
    (opMon ν.toList a.2.2.2.1 (tpow (ptn a.2.2.2.2.2.2)))).num

private theorem aEntry_cast (a : FactorInput) (ν : Ptn) :
    (aEntry a ν : ℚ) = coef ν (aFam (ptn a.2.2.2.2.1)) :=
  GeneralPieces.ThmHalfPieces.cast_num_coef (isInt_aFam _) _

private theorem monomialEntry_cast (a : FactorInput) (ν : Ptn) :
    (monomialEntry a ν : ℚ) =
      coef (ptn a.2.2.2.2.2.1) (opMon ν.toList a.2.2.2.1 (tpow (ptn a.2.2.2.2.2.2))) :=
  GeneralPieces.ThmHalfPieces.cast_num_coef (isInt_opMon (isInt_tpow _) _ _) _

private theorem monomialValue_eq (a : FactorInput) (ν : List ℕ) :
    monomialValue a ν = monomialEntry a (ptn ν) := by
  unfold monomialValue monomialEntry
  have hp : (toPNats ν).Perm (ptn ν).toList :=
    Multiset.coe_eq_coe.mp ((Multiset.coe_toList (ptn ν)).symm)
  rw [GeneralPieces.opFacts.perm _ _ _ _ hp]

private theorem firstTermValue_eq {lam : ℕ} {q : FirstTermInput} (hq : firstValid lam q) :
    firstTermValue q = (-1) ^ q.1.1.2.2.1 *
      ((q.1.2 + q.1.1.1.length).choose q.1.1.2.2.1 : ℤ) *
      aEntry q.1.1 (ptn (firstSelect q)) * monomialEntry q.1.1 (ptn (firstSelect q)) := by
  let a := q.1.1
  let ν := firstSelect q
  obtain ⟨hw, hp⟩ := firstSelect_spec hq
  obtain ⟨_, ha, hcap, _⟩ := hq
  have hξ (x : ℕ) (hx : x ∈ a.2.2.2.2.1) : 0 < x ∧ x ≤ a.1.length :=
    ⟨ha.monomialPos _ hx, (ListP.le_sum_of_mem hx).trans ha.monomialWt.le⟩
  have hν (x : ℕ) (hx : x ∈ ν) : 0 < x ∧ x ≤ a.1.length :=
    ⟨hp _ hx, (ListP.le_sum_of_mem hx).trans (hw.trans_le hcap)⟩
  have hcoef : (formProduct (firstCoefficient (q, ν))).coeff
      (targetExponent (firstCoefficient (q, ν))) = aEntry a (ptn ν) := by
    apply Int.cast_injective (α := ℚ)
    rw [aEntry_cast]
    exact familyCoefficient_eq a.1.length _ _ hξ hν
  unfold firstTermValue firstFinish
  dsimp only
  change (if a.2.2.1 ≤ min q.1.2 a.1.length + a.1.length then _ else _) = _
  rw [min_eq_left hcap, hcoef, monomialValue_eq]
  split_ifs with hi
  · rw [min_eq_left hi, chooseZ_eq, Ring.choose_natCast, sgnZ_eq, ClauseBound.Rec.ite_even_natCast]
    ring
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]
    simp

private abbrev WeightInput := FactorInput × ℕ

private def weightCount (q : WeightInput) : ℕ := countAt q.1.2.1 q.2 q.2

private noncomputable def weightValue (q : WeightInput) : ℤ :=
  ∑ j ∈ range (weightCount q), firstTermValue (q, j)

private theorem weightValue_eq {lam : ℕ} {q : WeightInput} (hl : 1 ≤ lam)
    (ha : FactorValid lam q.1) (hw : q.2 ≤ q.1.1.length) :
    weightValue q =
      ∑ ν ∈ ptns q.2, (-1) ^ q.1.2.2.1 * ((q.2 + q.1.1.length).choose q.1.2.2.1 : ℤ) *
        aEntry q.1 ν * monomialEntry q.1 ν := by
  unfold weightValue
  calc
    _ = ∑ j ∈ range (weightCount q), (-1) ^ q.1.2.2.1 * ((q.2 + q.1.1.length).choose q.1.2.2.1 : ℤ) *
        aEntry q.1 (ptn (firstSelect (q, j))) * monomialEntry q.1 (ptn (firstSelect (q, j))) :=
      sum_congr rfl fun j hj => firstTermValue_eq (q := (q, j)) ⟨hl, ha, hw, mem_range.mp hj⟩
    _ = _ := by
      unfold firstSelect weightCount
      dsimp only
      rw [min_eq_left hw, ha.counts]
      exact sum_partitionAt (R := ℤ) (4 * q.1.1.length) (4 * q.1.1.length) q.2
        (by omega) (by omega) (fun ν => (-1) ^ q.1.2.2.1 *
          ((q.2 + q.1.1.length).choose q.1.2.2.1 : ℤ) * aEntry q.1 ν * monomialEntry q.1 ν)

/-- The first operator factor is evaluated with nested bounded counters
over weights and partition ranks. The coefficient and mode calls each use
the finite-difference evaluator. -/
theorem firstFactor_runs :
    BoundedRuns firstFactor (fun lam a z => 1 ≤ lam ∧ FactorValid lam a ∧
      z = fa a.1.length a.2.2.1 a.2.2.2.1 (ptn a.2.2.2.2.1)
        (ptn a.2.2.2.2.2.1) (ptn a.2.2.2.2.2.2)) := by
  obtain ⟨c, hc⟩ := exp_partition_count
  obtain ⟨ht⟩ := firstTerm_poly
  let M := Stepped.sumRange weightCount firstTerm
  let H (lam : ℕ) (q : WeightInput) := 1 ≤ lam ∧ FactorValid lam q.1 ∧ q.2 ≤ q.1.1.length
  have hcount : PolyT weightCount := countAt_polyT (by fun_prop) PolyT.id'.snd PolyT.id'.snd
  let : IsPolyT M := IsPolyT.sumRange hcount
  have hM : BoundedRuns M (fun lam q z => H lam q ∧ z = weightValue q) := by
    have h := BoundedRuns.sumRange (valid := H) firstTerm_runs hcount c (fun l hl q hq => by
      obtain ⟨_, ha, hw⟩ := hq
      unfold weightCount
      rw [ha.counts, countAt_partitionCounts (by omega) (by omega), ← partsOf, length_partsOf]
      exact (hc l hl q.2 (by rw [← ha.height]; omega)).1)
    exact h.mono (by
      rintro l q _ ⟨hQ, rfl⟩
      obtain ⟨hl, ha, hw⟩ := hQ
      exact ⟨⟨hl, ha, hw⟩, (fun j => firstTermValue (q, j)),
        fun j hj => ⟨⟨hl, ha, hw, hj⟩, rfl⟩, rfl⟩)
  have houter : PolyT fun a : FactorInput => a.1.length + 1 := by fun_prop
  have h := hM.sumRange (valid := fun l a => 1 ≤ l ∧ FactorValid l a) houter c (fun l hl a ha =>
    (hc l hl a.1.length (by rw [← ha.2.height]; omega)).2)
  apply h.mono
  rintro l a _ ⟨hl, ha, rfl⟩
  refine ⟨⟨hl, ha⟩, (fun w => weightValue (a, w)), ?_, ?_⟩
  · intro j hj
    exact ⟨⟨hl, ha, Nat.lt_succ_iff.mp hj⟩, rfl⟩
  · rw [fa_eq_partition_sum _ _ _ _ _ _ (aEntry a) (monomialEntry a)
      (fun ν _ => aEntry_cast a ν) (fun ν _ => monomialEntry_cast a ν)]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun w hw => ?_
    change _ = weightValue (a, w)
    rw [weightValue_eq (q := (a, w)) hl ha (Nat.lt_succ_iff.mp (mem_range.mp hw)), Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

end DLP.Space
