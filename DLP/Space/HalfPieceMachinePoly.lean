module

public import DLP.Space.HalfPieceMachine
public import DLP.Space.ModeEvaluatorPoly

@[expose] public section

set_option maxHeartbeats 2000000

namespace DLP.Space

open Groundwork Groundwork.Prog PiecesCounted ClauseBound.Alg
open ClauseBound.Inst.Half ClauseBound.Inst.Rec

private theorem familyPowers_polyT {α : Type} [Enc α] {h : α → ℕ} {ν : α → List ℕ}
    (hh : Unary h) (hν : PolyT ν) : PolyT fun q => familyPowers (h q) (ν q) := by
  have hν' := hν.comp (g := fun q : α × ℕ => q.1) PolyT.id'.fst
  unfold familyPowers
  exact PolyT.map (by fun_prop) (PolyT.range hh)

private theorem familyRows_polyT {α : Type} [Enc α] {h : α → ℕ} {ξ : α → List ℕ}
    (hh : Unary h) (hξ : PolyT ξ) : PolyT fun q => familyRows (h q) (ξ q) := by
  unfold familyRows
  have hbase : PolyT fun p : α × ℕ => (List.range (h p.1)).map fun j =>
      sgnZ ((p.2 - 1 : ℕ) : ℤ) * chooseZ (p.2 : ℤ) (min (j + 1) (h p.1)) := by
    refine PolyT.map ?_ (PolyT.range (hh.comp PolyT.id'.fst))
    have hu : Unary (fun p : (α × ℕ) × ℕ => h p.1.1) :=
      hh.comp PolyT.id'.fst.fst
    have hm := unary_min_right (PolyT.id'.snd.add (PolyT.const 1)) hu
    have hchoose := chooseZ_polyT (a := fun p : (α × ℕ) × ℕ => (p.1.2 : ℤ))
      (by fun_prop) hm
    fun_prop
  exact PolyT.map (hbase.congr fun p => List.map_congr_left fun j hj => by
    rw [min_eq_left (List.mem_range.mp hj)]) hξ

theorem familyEncode_polyT {α : Type} [Enc α] {h : α → ℕ}
    {ξ ν : α → List ℕ} (hh : Unary h) (hξ : PolyT ξ) (hν : PolyT ν) :
    PolyT fun q => encodeCoefficient (familyPowers (h q) (ν q)) (familyRows (h q) (ξ q)) := by
  have hp := familyPowers_polyT hh hν
  refine encodeCoefficient_polyT hp (familyRows_polyT hh hξ) ?_
  have hget := PolyT.getD (hp.comp (g := fun p : α × ℕ => p.1) PolyT.id'.fst) PolyT.id'.snd
    (PolyT.const 0)
  refine (Unary.of_length (hν.comp (g := fun p : α × ℕ => p.1) PolyT.id'.fst)).of_le hget ?_
  intro p
  unfold familyPowers
  by_cases h : p.2 < h p.1
  · rw [getD_map_range _ _ h]
    exact List.count_le_length
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    exact Nat.zero_le _

theorem modeInput_polyT {α : Type} [Enc α] {a : α → FactorInput} {ν : α → List ℕ}
    (ha : PolyT a) (hν : PolyT ν) : PolyT fun q => modeInput (a q) (ν q) := by
  have hM := (Unary.const 12).mul (Unary.of_length ha.fst)
  unfold modeInput
  have hU : PolyT fun q => List.replicate (12 * (a q).1.length) () := hM
  fun_prop

theorem firstSelect_polyT : PolyT firstSelect := by
  unfold firstSelect
  have hbound : Unary fun q : FirstTermInput => q.1.1.1.length := Unary.of_length (by fun_prop)
  have hw : Unary fun q : FirstTermInput => min q.1.2 q.1.1.1.length :=
    unary_min_right (by fun_prop) hbound
  exact partitionAt_polyT (by fun_prop) hw hw (by fun_prop)

theorem firstCoefficient_polyT : PolyT firstCoefficient := by
  unfold firstCoefficient
  exact familyEncode_polyT (Unary.of_length (by fun_prop)) (by fun_prop) PolyT.id'.snd

theorem firstMode_polyT : PolyT firstMode := by
  unfold firstMode
  exact modeInput_polyT (by fun_prop) PolyT.id'.snd

private abbrev FirstFinishInput := (FirstTermInput × List ℕ) × ℤ

theorem firstFinish_polyT : PolyT firstFinish := by
  unfold firstFinish
  dsimp only
  have hh : Unary fun q : FirstFinishInput => q.1.1.1.1.1.length := Unary.of_length (by fun_prop)
  have hw : Unary fun q : FirstFinishInput => min q.1.1.1.2 q.1.1.1.1.1.length :=
    unary_min_right (by fun_prop) hh
  have hN := hw.add hh
  have hi : PolyT fun q : FirstFinishInput => q.1.1.1.1.2.2.1 := by fun_prop
  have hc := chooseZ_polyT (PolyT.natCast hN.poly) (unary_min_right hi hN)
  fun_prop

theorem firstTerm_poly : Nonempty (IsPolyT firstTerm) := by
  obtain ⟨hm⟩ := modeMachine_poly
  obtain ⟨hc⟩ := homogeneousCoefficient_poly
  let : IsPolyT (Stepped.ofFun firstSelect) := IsPolyT.ofFun firstSelect_polyT
  let : IsPolyT (Stepped.mapIn firstCoefficient homogeneousCoefficient) :=
    IsPolyT.mapIn firstCoefficient_polyT
  let : IsPolyT (Stepped.mapIn firstMode modeMachine) := IsPolyT.mapIn firstMode_polyT
  let : IsPolyT (Stepped.ofFun firstFinish) := IsPolyT.ofFun firstFinish_polyT
  let : IsPolyT (Stepped.mul2 (Stepped.mapIn firstCoefficient homogeneousCoefficient)
      (Stepped.mapIn firstMode modeMachine)) := IsPolyT.mul2
  let : IsPolyT (Stepped.bind (Stepped.mul2 (Stepped.mapIn firstCoefficient homogeneousCoefficient)
      (Stepped.mapIn firstMode modeMachine)) (Stepped.ofFun firstFinish)) := IsPolyT.bind
  exact ⟨IsPolyT.bind⟩

theorem firstFactor_poly : Nonempty (IsPolyT firstFactor) := by
  obtain ⟨h⟩ := firstTerm_poly
  let : IsPolyT (Stepped.sumRange (fun a : FactorInput × ℕ => countAt a.1.2.1 a.2 a.2) firstTerm) :=
    IsPolyT.sumRange (countAt_polyT (by fun_prop) (by fun_prop) (by fun_prop))
  exact ⟨IsPolyT.sumRange (by fun_prop)⟩

theorem secondFactor_poly : Nonempty (IsPolyT secondFactor) := by
  obtain ⟨hm⟩ := modeMachine_poly
  let prep (a : FactorInput) := modeInput a a.2.2.2.2.1
  let post (p : FactorInput × ℤ) : ℤ :=
    ((factN p.1.1.length / zzF p.1.2.2.2.2.1 : ℕ) : ℤ) * p.2
  have hp : PolyT prep := modeInput_polyT PolyT.id' (by fun_prop)
  have hf : PolyT post := by
    have hF : PolyT fun p : FactorInput × ℤ => factN p.1.1.length :=
      factN_polyT (Unary.of_length PolyT.id'.fst.fst)
    have hz : PolyT fun p : FactorInput × ℤ => zzF p.1.2.2.2.2.1 :=
      zzF_polyT (by fun_prop)
    exact PolyT.mulZ (PolyT.natCast (hF.div hz)) PolyT.id'.snd
  let : IsPolyT (Stepped.mapIn prep modeMachine) := IsPolyT.mapIn hp
  let : IsPolyT (Stepped.ofFun post) := IsPolyT.ofFun hf
  exact ⟨IsPolyT.bind⟩

theorem pieceContext_polyT (c₀ : ℕ) : PolyT (pieceContext c₀) := by
  have hh := hF_unary c₀ (α := List Unit × Question) (Unary.of_length PolyT.id'.fst)
  have hW := (Unary.const 4).mul hh
  exact PolyT.prodMk hh (partitionCounts_polyT hW hW)

theorem partitionOfBits_polyT {α : Type} [Enc α] {p : α → PieceContext} {bits : α → List Bool}
    (hp : PolyT p) (hb : PolyT bits) : PolyT fun x => partitionOfBits (p x) (bits x) := by
  have hh := Unary.of_length hp.fst
  exact partitionAt_polyT hp.snd hh hh (PolyT.ofWord' hb)

theorem factorInput_polyT {α : Type} [Enc α] {p : α → PieceContext} {tr side : α → Bool}
    {s : α → ℤ} {a b : α → List ℕ} {label : α → ℕ × List ℕ}
    (hp : PolyT p) (ht : PolyT tr) (hd : PolyT side) (hs : PolyT s)
    (ha : PolyT a) (hb : PolyT b) (hl : PolyT label) :
    PolyT fun x => factorInput (p x) (tr x) (side x) (s x) (a x) (b x) (label x) := by
  unfold factorInput
  have h₂ : PolyT fun x => ((p x).1.length : ℤ) := PolyT.natCast hp.fst.length
  dsimp only
  fun_prop

theorem prepareFactor_polyT : PolyT prepareFactor := by
  have hlabel : PolyT fun q : FactorQuery => partitionLabelAt q.1.2 q.2.1.1 q.1.1.length
      q.2.2.1 (ofWord q.2.2.2.2.2) :=
    partitionLabelAt_polyT PolyT.id'.fst.snd PolyT.id'.snd.fst.fst
      (Unary.of_length PolyT.id'.fst.fst) PolyT.id'.snd.snd.fst (PolyT.ofWord' (by fun_prop))
  have hA := partitionOfBits_polyT (α := FactorQuery × (ℕ × List ℕ)) PolyT.id'.fst.fst
    (bits := fun p => p.1.2.2.2.1) (by fun_prop)
  have hB := partitionOfBits_polyT (α := FactorQuery × (ℕ × List ℕ)) PolyT.id'.fst.fst
    (bits := fun p => p.1.2.2.2.2.1) (by fun_prop)
  exact PolyT.optionMap (factorInput_polyT PolyT.id'.fst.fst
    PolyT.id'.fst.snd.fst.fst PolyT.id'.fst.snd.fst.snd PolyT.id'.fst.snd.snd.fst
    hA hB PolyT.id'.snd) hlabel

theorem factorQueryMachine_poly : Nonempty (IsPolyT factorQueryMachine) := by
  obtain ⟨h1⟩ := firstFactor_poly
  obtain ⟨h2⟩ := secondFactor_poly
  let : IsPolyT (Stepped.ofFun prepareFactor) := IsPolyT.ofFun prepareFactor_polyT
  let : IsPolyT (Stepped.mapIn (Prod.snd : FactorQuery × FactorInput → FactorInput) firstFactor) :=
    IsPolyT.mapIn PolyT.id'.snd
  let : IsPolyT (Stepped.mapIn (Prod.snd : FactorQuery × FactorInput → FactorInput) secondFactor) :=
    IsPolyT.mapIn PolyT.id'.snd
  let : IsPolyT (Stepped.ite (fun p : FactorQuery × FactorInput => p.1.2.1.2)
      (Stepped.mapIn Prod.snd secondFactor) (Stepped.mapIn Prod.snd firstFactor)) :=
    IsPolyT.ite (by fun_prop)
  exact ⟨IsPolyT.optBind (PolyT.const 0)⟩

private abbrev VInput := (ValueQuery × ℕ) × (ℕ × List ℕ)

theorem valueLabel_polyT : PolyT fun p : ValueQuery × ℕ => valueLabel p.1 p.2 :=
  partitionLabelAt_polyT (by fun_prop) (PolyT.const false)
    (Unary.of_length (w := fun p : ValueQuery × ℕ => p.1.1.1) (by fun_prop))
    (by fun_prop) PolyT.id'.snd

theorem valueTerm_poly : Nonempty (IsPolyT valueTerm) := by
  obtain ⟨h1⟩ := firstFactor_poly
  obtain ⟨h2⟩ := secondFactor_poly
  let left (p : VInput) := factorInput p.1.1.1 false false p.1.1.2.1
    (partitionOfBits p.1.1.1 p.1.1.2.2.1) (partitionOfBits p.1.1.1 p.1.1.2.2.2.1) p.2
  let right (p : VInput) := factorInput p.1.1.1 false true p.1.1.2.1
    (partitionOfBits p.1.1.1 p.1.1.2.2.2.2.1) (partitionOfBits p.1.1.1 p.1.1.2.2.2.2.2) p.2
  have hc : PolyT fun p : VInput => p.1.1.1 := by fun_prop
  have hs : PolyT fun p : VInput => p.1.1.2.1 := by fun_prop
  have hl : PolyT left := factorInput_polyT hc (PolyT.const false) (PolyT.const false) hs
    (partitionOfBits_polyT hc (by fun_prop)) (partitionOfBits_polyT hc (by fun_prop)) PolyT.id'.snd
  have hr : PolyT right := factorInput_polyT hc (PolyT.const false) (PolyT.const true) hs
    (partitionOfBits_polyT hc (by fun_prop)) (partitionOfBits_polyT hc (by fun_prop)) PolyT.id'.snd
  let : IsPolyT (Stepped.ofFun fun p : ValueQuery × ℕ => valueLabel p.1 p.2) :=
    IsPolyT.ofFun valueLabel_polyT
  let : IsPolyT (Stepped.mapIn left firstFactor) := IsPolyT.mapIn hl
  let : IsPolyT (Stepped.mapIn right secondFactor) := IsPolyT.mapIn hr
  let : IsPolyT (Stepped.mul2 (Stepped.mapIn left firstFactor) (Stepped.mapIn right secondFactor)) :=
    IsPolyT.mul2
  exact ⟨IsPolyT.optBind (PolyT.const 0)⟩

theorem valueQueryMachine_poly : Nonempty (IsPolyT valueQueryMachine) := by
  obtain ⟨h⟩ := valueTerm_poly
  exact ⟨IsPolyT.sumRange (RrowF_polyT (Unary.of_length PolyT.id'.fst.fst) PolyT.id'.snd.fst)⟩

private theorem pieceCap_polyT {α : Type} [Enc α] {p : α → PieceContext}
    {tr : α → Bool} {s : α → ℤ} (hp : PolyT p) (ht : PolyT tr) (hs : PolyT s) :
    PolyT fun x => pieceCap (p x) (tr x) (s x) := by
  have hh := Unary.of_length hp.fst
  have htest : PolyT fun x => decide (tr x = true) := ht.congr (fun x => (Bool.decide_coe (tr x)).symm)
  exact PolyT.natCast (CertSmall.clog_polyT (PolyT.ite' htest (RcolF_polyT hh hs) (RrowF_polyT hh hs)))

attribute [local fun_prop] pieceCap_polyT

theorem splitQuery_polyT (c₀ : ℕ) : PolyT (splitQuery c₀) := by
  let G := List Unit × Question
  let h (g : G) := (pieceContext c₀ g).1.length
  have hp := pieceContext_polyT c₀
  have hh : Unary h := Unary.of_length hp.fst
  have hnum : PolyT fun g : G => (factN (h g) : ℤ) := PolyT.natCast (factN_polyT hh)
  have hidx : PolyT fun g : G => (List.range (4 * h g + 1)).map fun j : ℕ => (j : ℤ) - 2 * h g :=
    PolyT.map (by have := hh.poly; fun_prop)
      (PolyT.range (((Unary.const 4).mul hh).add (Unary.const 1)))
  unfold splitQuery
  dsimp only
  fun_prop

/-- Every transition, including preprocessing and each nested call,
uses ETH's polynomial-time step interface. -/
theorem halfPieceMachine_poly (c₀ : ℕ) : Nonempty (IsPolyT (halfPieceMachine c₀)) := by
  obtain ⟨hv⟩ := valueQueryMachine_poly
  obtain ⟨hf⟩ := factorQueryMachine_poly
  let : IsPolyT (Stepped.ofFun (splitQuery c₀)) := IsPolyT.ofFun (splitQuery_polyT c₀)
  let : IsPolyT (Stepped.ofFun (id : Answer → Answer)) := IsPolyT.ofFun PolyT.id'
  let : IsPolyT (Stepped.mapOut valueQueryMachine (Sum.inl : ℤ → Answer)) :=
    IsPolyT.mapOut (by fun_prop)
  let : IsPolyT (Stepped.mapOut factorQueryMachine (Sum.inl : ℤ → Answer)) :=
    IsPolyT.mapOut (by fun_prop)
  let nested := Stepped.branch id (Stepped.mapOut valueQueryMachine (Sum.inl : ℤ → Answer))
    (Stepped.mapOut factorQueryMachine (Sum.inl : ℤ → Answer))
  let : IsPolyT nested := IsPolyT.branch PolyT.id'
  let sup := Stepped.branch (Prod.snd : (List Unit × Question) × (Answer ⊕ (ValueQuery ⊕ FactorQuery)) → _)
    (Stepped.ofFun id) nested
  let : IsPolyT sup := IsPolyT.branch PolyT.id'.snd
  exact ⟨IsPolyT.bind⟩

end DLP.Space
