module

public import DLP.Space.HalfPieceFactorRuns
public import GeneralPieces.Half.Order
public import ClauseBound.Inst.HalfAll

@[expose] public section

set_option maxHeartbeats 1500000

namespace DLP.Space

open Groundwork Groundwork.Prog Finset AppHalfPieces
open GeneralPieces (ptn toN)
open GeneralPieces.ThmHalfPieces (fa fb)
open ClauseBound.Inst.Half ClauseBound.Inst.Rec ClauseBound.Alg

/-- The height and count table of an Appendix B query. -/
structure QueryContextValid (lam : ℕ) (p : PieceContext) : Prop where
  height : p.1.length = hOf lam
  counts : p.2 = partitionCounts (4 * p.1.length) (4 * p.1.length)

def referenceLabels (tr : Bool) (h : ℕ) (s : ℤ) :=
  labs (allTab (4 * h)) tr h s

def referencePartition (h : ℕ) (w : List Bool) :=
  encF (allTab (4 * h)) h w

private theorem partitionOfBits_eq {lam : ℕ} {p : PieceContext} (hp : QueryContextValid lam p)
    {bits : List Bool} (hb : bits.length = lam) :
    partitionOfBits p bits = referencePartition p.1.length bits := by
  have hn : ofWord bits < Partitions.p p.1.length := by
    have hlt := Groundwork.ofWord_lt bits
    rw [hb] at hlt
    exact hlt.trans_le (hp.height ▸ (GeneralPieces.hOfSpec lam).2.1)
  unfold partitionOfBits referencePartition encF
  rw [hp.counts, allTab_getD (by omega : p.1.length ≤ 4 * p.1.length)]
  unfold ClauseBound.Part.partsOf
  apply partitionAt_eq (by omega) (by omega)
  rwa [← ClauseBound.Part.partsOf, ClauseBound.Part.length_partsOf]

private theorem referencePartition_spec {lam : ℕ} {p : PieceContext} (hp : QueryContextValid lam p)
    {bits : List Bool} (hb : bits.length = lam) :
    ClauseBound.Boson.Pos (referencePartition p.1.length bits) ∧
      (referencePartition p.1.length bits).sum = p.1.length := by
  have hbit : bitsOf (PiecesCounted.toBits lam bits) = bits :=
    PiecesCounted.bitsOf_toBits hb
  have hh : 1 ≤ p.1.length := hp.height ▸ (by have := (GeneralPieces.hOfSpec lam).1; omega)
  have hp' : 2 ^ lam ≤ Partitions.p p.1.length := hp.height ▸ (GeneralPieces.hOfSpec lam).2.1
  have h := (stEnc lam p.1.length hh hp').1 (PiecesCounted.toBits lam bits)
  unfold ell at h
  rw [hbit] at h
  exact ⟨h.1, h.2.1⟩

private theorem factorInput_valid {lam : ℕ} {p : PieceContext} (hp : QueryContextValid lam p)
    {tr side : Bool} {s : ℤ} (hs : |s| ≤ 2 * (p.1.length : ℤ))
    {a b : List Bool} (ha : a.length = lam) (hb : b.length = lam)
    {idx : ℕ × List ℕ} (hi : idx ∈ referenceLabels tr p.1.length s) :
    FactorValid lam (factorInput p tr side s (partitionOfBits p a) (partitionOfBits p b) idx) := by
  obtain ⟨hA, hwA⟩ := referencePartition_spec hp ha
  obtain ⟨hB, hwB⟩ := referencePartition_spec hp hb
  obtain ⟨hτ, hi'⟩ := (stLabs tr p.1.length s hs).2.2 _ hi
  obtain ⟨hwτ, hPτ, _⟩ := mem_flatten_allTab.mp hτ
  rw [partitionOfBits_eq hp ha, partitionOfBits_eq hp hb]
  have hS := abs_le.mp hs
  have hleft : |s - (p.1.length : ℤ) + idx.1| ≤ 3 * (p.1.length : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have hright : |(p.1.length : ℤ) - s - idx.1| ≤ 3 * (p.1.length : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have hWA : (referencePartition p.1.length a).sum ≤ 4 * p.1.length := by omega
  have hWB : (referencePartition p.1.length b).sum ≤ 4 * p.1.length := by omega
  cases tr <;> cases side <;> simp only [factorInput, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨hp.height, hp.counts, hA, hwA, hPτ, hwτ, hB, hWB, hleft⟩
  · exact ⟨hp.height, hp.counts, hB, hwB, hA, hWA, hPτ, hwτ, hright⟩
  · exact ⟨hp.height, hp.counts, hA, hwA, hB, hWB, hPτ, hwτ, hleft⟩
  · exact ⟨hp.height, hp.counts, hB, hwB, hPτ, hwτ, hA, hWA, hright⟩

private noncomputable def factorValue (side : Bool) (a : FactorInput) : ℤ :=
  if side then fb a.2.2.2.1 (ptn a.2.2.2.2.1) (ptn a.2.2.2.2.2.1) (ptn a.2.2.2.2.2.2)
  else fa a.1.length a.2.2.1 a.2.2.2.1 (ptn a.2.2.2.2.1) (ptn a.2.2.2.2.2.1) (ptn a.2.2.2.2.2.2)

private theorem factorValue_eq (lam : ℕ) (tr side : Bool) (p : PieceContext) (s : ℤ)
    (a b : List Bool) (label : ℕ × List ℕ) (hp : QueryContextValid lam p)
    (hs : |s| ≤ 2 * (p.1.length : ℤ)) (ha : a.length = lam) (hb : b.length = lam)
    (hi : label ∈ referenceLabels tr p.1.length s) :
    factorValue side (factorInput p tr side s (partitionOfBits p a) (partitionOfBits p b) label) =
      valK tr (!side) p.1.length s (referencePartition p.1.length a)
        (referencePartition p.1.length b) label := by
  have hV := factorInput_valid hp (side := side) hs ha hb hi
  let x := factorInput p tr side s (partitionOfBits p a) (partitionOfBits p b) label
  have hν := hV.monomialPos
  have hw := hV.monomialWt
  have hπ := GeneralPieces.Half.toN_ptn hV.targetPos
  have hσ := GeneralPieces.Half.toN_ptn hV.sourcePos
  have htop := GeneralPieces.Half.topK_eq hν hw x.2.2.1 x.2.2.2.1
      (ptn x.2.2.2.2.2.1) (ptn x.2.2.2.2.2.2)
  have hbot := GeneralPieces.Half.botK_eq hν hw x.2.2.2.1
      (ptn x.2.2.2.2.2.1) (ptn x.2.2.2.2.2.2)
  rw [hπ, hσ] at htop hbot
  apply Int.cast_injective (α := ℚ)
  change (factorValue side x : ℚ) = _
  cases side with
  | false =>
    change (fa x.1.length x.2.2.1 x.2.2.2.1 _ _ _ : ℚ) = _
    rw [fa, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      GeneralPieces.ThmHalfPieces.cast_num_coef (AppHalfPieces.pieceFacts.int_a _ _ _ _ _)]
    rw [← htop]
    simp only [x, partitionOfBits_eq hp ha, partitionOfBits_eq hp hb, factorInput, valK]
    cases tr <;> rfl
  | true =>
    change (fb x.2.2.2.1 _ _ _ : ℚ) = _
    rw [fb, GeneralPieces.ThmHalfPieces.cast_num_coef (AppHalfPieces.pieceFacts.int_b _ _ _), ← hbot]
    simp only [x, partitionOfBits_eq hp ha, partitionOfBits_eq hp hb, factorInput, valK]
    cases tr <;> rfl

def factorQueryValid (lam : ℕ) (q : FactorQuery) : Prop :=
  1 ≤ lam ∧ QueryContextValid lam q.1 ∧ |q.2.2.1| ≤ 2 * (q.1.1.length : ℤ) ∧
    q.2.2.2.1.length = lam ∧ q.2.2.2.2.1.length = lam

def factorReference (q : FactorQuery) : ℤ :=
  ((referenceLabels q.2.1.1 q.1.1.length q.2.2.1)[ofWord q.2.2.2.2.2]?).elim 0
    (valK q.2.1.1 (!q.2.1.2) q.1.1.length q.2.2.1
      (referencePartition q.1.1.length q.2.2.2.1) (referencePartition q.1.1.length q.2.2.2.2.1))

theorem factorQueryMachine_runs :
    BoundedRuns factorQueryMachine (fun lam q z => factorQueryValid lam q ∧ z = factorReference q) := by
  obtain ⟨hf⟩ := firstFactor_poly
  obtain ⟨hs⟩ := secondFactor_poly
  let X := FactorQuery × FactorInput
  let pred (x : X) := x.1.2.1.2
  let N := Stepped.ite pred (Stepped.mapIn Prod.snd secondFactor) (Stepped.mapIn Prod.snd firstFactor)
  have hF := firstFactor_runs.mapIn (f := (Prod.snd : X → FactorInput)) PolyT.id'.snd
  have hS := secondFactor_runs.mapIn (f := (Prod.snd : X → FactorInput)) PolyT.id'.snd
  have hN : BoundedRuns N (fun lam x z => 1 ≤ lam ∧ FactorValid lam x.2 ∧ z = factorValue (pred x) x.2) := by
    refine (hS.branch hF (IsPolyT.iteSel_poly (show PolyT pred by unfold pred; fun_prop))).mono ?_
    rintro l x _ ⟨hl, hx, rfl⟩
    cases e : pred x <;> simp [Stepped.iteSel, factorValue, e, hx, hl]
  let : IsPolyT (Stepped.ofFun prepareFactor) := IsPolyT.ofFun prepareFactor_polyT
  apply ((BoundedRuns.ofFun prepareFactor_polyT).optBind hN (PolyT.const 0)).mono
  rintro lam q _ ⟨⟨hl, hp, hs', ha, hb⟩, rfl⟩
  refine ⟨prepareFactor q, rfl, ?_⟩
  have hlabel := partitionLabelAt_eq q.2.1.1 q.1.1.length q.2.2.1 (ofWord q.2.2.2.2.2) hs'
  unfold prepareFactor factorReference referenceLabels
  dsimp only
  rw [hp.counts, hlabel]
  cases e : (labs (allTab (4 * q.1.1.length)) q.2.1.1 q.1.1.length q.2.2.1)[ofWord q.2.2.2.2.2]? with
  | none => rfl
  | some label =>
    have hi := List.mem_of_getElem? e
    exact ⟨hl, factorInput_valid hp hs' ha hb hi,
      (factorValue_eq lam _ _ _ _ _ _ _ hp hs' ha hb hi).symm⟩

def valueQueryValid (lam : ℕ) (q : ValueQuery) : Prop :=
  1 ≤ lam ∧ QueryContextValid lam q.1 ∧ |q.2.1| ≤ 2 * (q.1.1.length : ℤ) ∧
    q.2.2.1.length = lam ∧ q.2.2.2.1.length = lam ∧
    q.2.2.2.2.1.length = lam ∧ q.2.2.2.2.2.length = lam

def referenceValueTerm (q : ValueQuery) (label : ℕ × List ℕ) : ℤ :=
  let h := q.1.1.length
  valK false true h q.2.1 (referencePartition h q.2.2.1)
    (referencePartition h q.2.2.2.1) label *
  valK false false h q.2.1 (referencePartition h q.2.2.2.2.1)
    (referencePartition h q.2.2.2.2.2) label

def valueReference (q : ValueQuery) : ℤ :=
  ((referenceLabels false q.1.1.length q.2.1).map (referenceValueTerm q)).sum

private theorem referenceRow_length (q : ValueQuery) (hs : |q.2.1| ≤ 2 * (q.1.1.length : ℤ)) :
    (referenceLabels false q.1.1.length q.2.1).length = RrowF q.1.1.length q.2.1 := by
  rw [RrowF_eq (abs_le.mp hs).2]
  exact (stLabs false q.1.1.length q.2.1 hs).1

private def referenceIndex (q : ValueQuery) (j : ℕ) : ℤ :=
  ((referenceLabels false q.1.1.length q.2.1)[j]?).elim 0 (referenceValueTerm q)

private abbrev TermPrep := (ValueQuery × ℕ) × (ℕ × List ℕ)

private def leftFactor (p : TermPrep) : FactorInput :=
  let q := p.1.1
  factorInput q.1 false false q.2.1 (partitionOfBits q.1 q.2.2.1)
    (partitionOfBits q.1 q.2.2.2.1) p.2

private def rightFactor (p : TermPrep) : FactorInput :=
  let q := p.1.1
  factorInput q.1 false true q.2.1 (partitionOfBits q.1 q.2.2.2.2.1)
    (partitionOfBits q.1 q.2.2.2.2.2) p.2

private theorem valueTerm_runs :
    BoundedRuns valueTerm (fun lam p z => valueQueryValid lam p.1 ∧
      p.2 < RrowF p.1.1.1.length p.1.2.1 ∧ z = referenceIndex p.1 p.2) := by
  obtain ⟨h1⟩ := firstFactor_poly
  obtain ⟨h2⟩ := secondFactor_poly
  have hc : PolyT fun p : TermPrep => p.1.1.1 := by fun_prop
  have hs : PolyT fun p : TermPrep => p.1.1.2.1 := by fun_prop
  have hl : PolyT leftFactor := factorInput_polyT hc (PolyT.const false) (PolyT.const false) hs
    (partitionOfBits_polyT hc (by fun_prop)) (partitionOfBits_polyT hc (by fun_prop)) PolyT.id'.snd
  have hr : PolyT rightFactor := factorInput_polyT hc (PolyT.const false) (PolyT.const true) hs
    (partitionOfBits_polyT hc (by fun_prop)) (partitionOfBits_polyT hc (by fun_prop)) PolyT.id'.snd
  let first := Stepped.mapIn leftFactor firstFactor
  let second := Stepped.mapIn rightFactor secondFactor
  let : IsPolyT first := IsPolyT.mapIn hl
  let : IsPolyT second := IsPolyT.mapIn hr
  let f (p : ValueQuery × ℕ) := valueLabel p.1 p.2
  let : IsPolyT (Stepped.ofFun f) := IsPolyT.ofFun valueLabel_polyT
  have h := (BoundedRuns.ofFun valueLabel_polyT).optBind
    ((firstFactor_runs.mapIn hl).mul2 (secondFactor_runs.mapIn hr)) (PolyT.const 0)
  apply h.mono
  rintro lam ⟨q, j⟩ _ ⟨⟨hL, hp, hS, hx, hy, hu, hv⟩, hj, rfl⟩
  have he : valueLabel q j = (referenceLabels false q.1.1.length q.2.1)[j]? := by
    unfold valueLabel referenceLabels
    rw [hp.counts, partitionLabelAt_eq _ _ _ _ hS]
  refine ⟨valueLabel q j, rfl, ?_⟩
  rw [he]
  unfold referenceIndex
  have hj' : j < (referenceLabels false q.1.1.length q.2.1).length :=
    (referenceRow_length q hS).symm ▸ hj
  rw [List.getElem?_eq_getElem hj']
  let label := (referenceLabels false q.1.1.length q.2.1)[j]
  have hi : label ∈ referenceLabels false q.1.1.length q.2.1 :=
    List.getElem_mem hj'
  let l := leftFactor ((q, j), label)
  let r := rightFactor ((q, j), label)
  refine ⟨factorValue false l, factorValue true r, ?_, ?_, ?_⟩
  · exact ⟨hL, factorInput_valid hp (side := false) hS hx hy hi, rfl⟩
  · exact ⟨factorInput_valid hp (side := true) hS hu hv hi, rfl⟩
  · exact (congrArg₂ Int.mul (factorValue_eq lam false false _ _ _ _ _ hp hS hx hy hi)
      (factorValue_eq lam false true _ _ _ _ _ hp hS hu hv hi)).symm

private theorem RrowF_exp_bound :
    ∃ c, ∀ lam, 1 ≤ lam → ∀ q : ValueQuery, valueQueryValid lam q →
      RrowF q.1.1.length q.2.1 ≤ 2 ^ (c * lam) := by
  obtain ⟨B, C, hB⟩ := ClauseBound.Part.exists_bounds
  obtain ⟨c, hc⟩ := GeneralPieces.Bits.exists_Delta_le hB
  refine ⟨c, fun l hl q hq => ?_⟩
  obtain ⟨_, hp, hS, _⟩ := hq
  have h1 := abs_le.mp hS
  rw [RrowF_eq h1.2]
  refine le_trans ?_ (hc l hl)
  rw [← hp.height]
  exact ClauseBound.Boson.Half.sum_pz_le
    (fun i => q.2.1 + i) (fun i j e => by omega) (fun i hi => by have := mem_range.mp hi; omega)

theorem valueQueryMachine_runs :
    BoundedRuns valueQueryMachine (fun lam q z => valueQueryValid lam q ∧ z = valueReference q) := by
  obtain ⟨ht⟩ := valueTerm_poly
  obtain ⟨c, hc⟩ := RrowF_exp_bound
  have hcount : PolyT fun q : ValueQuery => RrowF q.1.1.length q.2.1 :=
    RrowF_polyT (Unary.of_length PolyT.id'.fst.fst) PolyT.id'.snd.fst
  apply (valueTerm_runs.sumRange hcount c hc).mono
  rintro l q _ ⟨hq, rfl⟩
  refine ⟨hq, (referenceIndex q), fun j hj => ⟨hq, hj, rfl⟩, ?_⟩
  unfold valueReference
  rw [← referenceRow_length q hq.2.2.1, ← Fin.sum_univ_eq_sum_range]
  conv_lhs => rw [← List.ofFn_getElem (xs := referenceLabels false q.1.1.length q.2.1)]
  simp only [List.map_ofFn, List.sum_ofFn]
  exact sum_congr rfl fun j _ => by
    unfold referenceIndex
    rw [List.getElem?_eq_getElem j.isLt]
    rfl

end DLP.Space
