/-
Uses the original ETH data and the Appendix B specification of halfF.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
module

public import DLP.Space.HalfPieceQueryRuns
public import PiecesCounted.Half
public import PiecesCounted.PaddedData
public import GeneralPieces.Half.Main
import PiecesCounted.Basic
import PiecesCounted.Sizes

@[expose] public section

set_option maxHeartbeats 1500000

namespace DLP.Space

open Groundwork Groundwork.Prog PiecesCounted ClauseBound.Alg Finset
open ClauseBound.Inst.Half ClauseBound.Inst.Rec

abbrev OracleInput := List Unit × Question

def dataExponent (c₀ c : ℕ) : ℕ := max (c + 1) (2 * (halfF c₀ c).m)

noncomputable def halfData (c₀ c : ℕ) : Data :=
  ofPadded (halfF c₀ c) GeneralPieces.halfA (dataExponent c₀ c) (halfShift (halfF c₀ c))

theorem halfData_is {c₀ c : ℕ} (hC : ∀ lam, 1 ≤ lam → Cst c₀ c lam) :
    (halfData c₀ c).Is (1 / Real.sqrt 2) (dataExponent c₀ c) := by
  let P := halfF c₀ c
  have hP := ClauseBound.Inst.Half.Par.par_of_cst (GeneralPieces.stSpec AppHalfPieces.pieceFacts) hC
  have hR := GeneralPieces.of_par_realizes hP (Cert.halfF_keeps c₀ c)
    half_le lt_one (fun l hl =>
      GeneralPieces.half_realizes AppHalfPieces.pieceFacts 0 hl (hC l hl))
  apply ofPadded_is hR
  intro l hl
  have h := half_add_lt (hR.card l hl) (Nat.pow_pos (by omega))
  rw [halfShift, abs_neg, Nat.abs_cast]
  exact_mod_cast h

private theorem halfF_shift (c₀ c l : ℕ) :
    halfShift (halfF c₀ c) l = -(2 * (hF c₀ l : ℤ)) := by
  unfold halfShift
  change -(((4 * hF c₀ l + 1 - 1) / 2 : ℕ) : ℤ) = _
  rw [show (4 * hF c₀ l + 1 - 1) / 2 = 2 * hF c₀ l by omega]
  push_cast
  rfl

private theorem contextValid {c₀ c l : ℕ} {g : OracleInput} (hl : g.1.length = l)
    (hc : Cst c₀ c l) : QueryContextValid l (pieceContext c₀ g) := by
  unfold pieceContext
  exact ⟨by rw [List.length_replicate, hl, hF_eq hc.h_le, GeneralPieces.Lex.hOf_eq], by simp⟩

private theorem halfData_denominator (c₀ c l : ℕ) :
    ((halfData c₀ c).fam l).d = factN (hF c₀ l) := rfl

private theorem halfData_indices (c₀ c l : ℕ) :
    ((halfData c₀ c).fam l).I = Icc (-(2 * (hF c₀ l : ℤ))) (2 * (hF c₀ l : ℤ)) := by
  let h := hF c₀ l
  change ((range (4 * h + 1)).image fun i : ℕ => (i : ℤ) + halfShift (halfF c₀ c) l) = _
  rw [halfF_shift]
  ext s
  simp only [mem_image, mem_range, mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    exact ⟨(s + 2 * (h : ℤ)).toNat, by omega, by omega⟩

private theorem halfData_indexList (c₀ c l : ℕ) :
    ((halfData c₀ c).fam l).I.sort =
      (List.range (4 * hF c₀ l + 1)).map fun j : ℕ => (j : ℤ) - 2 * (hF c₀ l : ℤ) := by
  change ((range (4 * hF c₀ l + 1)).image fun i : ℕ => (i : ℤ) + halfShift (halfF c₀ c) l).sort = _
  rw [sort_image_shift, halfF_shift]
  simp [sub_eq_add_neg]

private theorem shiftedIndex {h : ℕ} {s : ℤ} (hs : |s| ≤ 2 * (h : ℤ)) :
    (s + 2 * (h : ℤ)).toNat < 4 * h + 1 ∧ ((s + 2 * (h : ℤ)).toNat : ℤ) - 2 * h = s := by
  have := abs_le.mp hs
  constructor <;> omega

private theorem halfData_cap {c₀ c l : ℕ} (hc : Cst c₀ c l) (tr : Bool) (s : ℤ)
    (hs : |s| ≤ 2 * (hF c₀ l : ℤ)) :
    (halfData c₀ c).cap l tr s = Nat.clog 2 (if tr then RcolF (hF c₀ l) s else RrowF (hF c₀ l) s) := by
  have h := hF_eq hc.h_le
  have hs' := hs
  rw [h] at hs'
  obtain ⟨hi, hi'⟩ := shiftedIndex hs'
  change (if tr then (halfF c₀ c).cap true 0 l (s - halfShift (halfF c₀ c) l).toNat
    else (halfF c₀ c).cap false 0 l (s - halfShift (halfF c₀ c) l).toNat) = _
  rw [halfF_shift, h, sub_neg_eq_add]
  cases tr
  · simp only [Bool.false_eq_true, ite_false]
    rw [Fact.cap_eq hc false 0 hi, hi', RrowF_eq (abs_le.mp hs').2]
    rfl
  · simp only [ite_true]
    rw [Fact.cap_eq hc true 0 hi, hi', RcolF_eq (abs_le.mp hs').1]
    rfl

private theorem halfData_fn {c₀ c l : ℕ} (hl : 1 ≤ l) (hc : Cst c₀ c l) (tr side : Bool) (s : ℤ)
    (hs : |s| ≤ 2 * (hF c₀ l : ℤ)) (a b : Pieces.Bits l) (θ : List Bool) :
    (halfData c₀ c).fn l tr side s (a, b) θ =
      ((referenceLabels tr (hF c₀ l) s)[ofWord θ]?).elim 0
        (valK tr (!side) (hF c₀ l) s (ell (hF c₀ l) a) (ell (hF c₀ l) b)) := by
  let h := ClauseBound.Part.hOf l
  let pad := List.replicate (2 ^ (dataExponent c₀ c * l)) ()
  have hpad : padLen h ≤ pad.length := by
    rw [padLen, Fact.deltaF_eq, List.length_replicate]
    exact hc.pad.trans (steps_le_of_le l (by unfold dataExponent; omega))
  have hh := hF_eq hc.h_le
  have hs' : |s| ≤ 2 * (h : ℤ) := by simpa only [h, hh] using hs
  obtain ⟨hi, hi'⟩ := shiftedIndex hs'
  have ht := stVal_all c₀ l pad hl hc.h_le hpad tr (!side) 0 (s + 2 * (h : ℤ)).toNat a b θ
  rw [Fact.sOf_eq hi, hi'] at ht
  change (if side then partH c₀ false ((pad, tr),
      (0, (s - halfShift (halfF c₀ c) l).toNat), (bitsOf a, bitsOf b, θ))
    else partH c₀ true ((pad, tr),
      (0, (s - halfShift (halfF c₀ c) l).toNat), (bitsOf a, bitsOf b, θ))) = _
  rw [halfF_shift, hh, sub_neg_eq_add]
  cases side <;> exact ht

private theorem halfData_value {c₀ c l : ℕ} (hc : Cst c₀ c l) (s : ℤ)
    (hs : |s| ≤ 2 * (hF c₀ l : ℤ)) (x y u v : Pieces.Bits l) :
    ((halfData c₀ c).fam l).A s x y u v =
      ((referenceLabels false (hF c₀ l) s).map fun p =>
        valK false true (hF c₀ l) s (ell (hF c₀ l) x) (ell (hF c₀ l) y) p *
        valK false false (hF c₀ l) s (ell (hF c₀ l) u) (ell (hF c₀ l) v) p).sum := by
  have hh := hF_eq hc.h_le
  let h := ClauseBound.Part.hOf l
  have hs' : |s| ≤ 2 * (h : ℤ) := by simpa only [h, hh] using hs
  obtain ⟨_, hi⟩ := shiftedIndex hs'
  change GeneralPieces.halfA l (s - halfShift (halfF c₀ c) l).toNat x y u v = _
  rw [halfF_shift, hh, sub_neg_eq_add, GeneralPieces.halfA, hi]
  have hpos : 1 ≤ h := (by omega : 1 ≤ 2).trans (ClauseBound.Part.two_le_hOf l)
  have hℓ (z : Pieces.Bits l) : ClauseBound.Boson.Pos (ell h z) ∧ (ell h z).sum = h :=
    let henc := (stEnc l h hpos (ClauseBound.Part.two_pow_le_p_hOf l)).1 z
    ⟨henc.1, henc.2.1⟩
  rw [GeneralPieces.ApcL_row_eq AppHalfPieces.pieceFacts hℓ hpos]
  exact ((stLabs false h s hs').2.1 (fun i τ =>
    ClauseBound.Boson.topK (ell h x) h i (s - h + i) τ ↑(ell h y) *
      ClauseBound.Boson.botK (ell h v) h (h - s - i) ↑(ell h u) τ)).symm

def splitAnswer (l : ℕ) (q : Answer ⊕ (ValueQuery ⊕ FactorQuery)) (a : Answer) : Prop :=
  q.elim (· = a) (fun q => q.elim
    (fun v => valueQueryValid l v ∧ a = .inl (valueReference v))
    (fun f => factorQueryValid l f ∧ a = .inl (factorReference f)))

theorem halfPieceMachine_bounded (c₀ : ℕ) :
    BoundedRuns (halfPieceMachine c₀) (fun l g a => splitAnswer l (splitQuery c₀ g) a) := by
  let seq := splitQuery c₀
  let V := Stepped.mapOut valueQueryMachine (Sum.inl : ℤ → Answer)
  let F := Stepped.mapOut factorQueryMachine (Sum.inl : ℤ → Answer)
  let s (l : ℕ) (v : ValueQuery) (a : Answer) :=
    valueQueryValid l v ∧ a = .inl (valueReference v)
  let t (l : ℕ) (f : FactorQuery) (a : Answer) :=
    factorQueryValid l f ∧ a = .inl (factorReference f)
  have hV : BoundedRuns V s := (valueQueryMachine_runs.mapOut Sum.inl).mono (by
    rintro l v _ ⟨hv, rfl⟩
    exact ⟨_, ⟨hv, rfl⟩, rfl⟩)
  have hF : BoundedRuns F t := (factorQueryMachine_runs.mapOut Sum.inl).mono (by
    rintro l f _ ⟨hf, rfl⟩
    exact ⟨_, ⟨hf, rfl⟩, rfl⟩)
  let S := Answer ⊕ (ValueQuery ⊕ FactorQuery)
  let : IsPolyT (Stepped.ofFun seq) := IsPolyT.ofFun (splitQuery_polyT c₀)
  let H := Stepped.ofFun (id : Answer → Answer)
  have hH := BoundedRuns.ofFun (PolyT.id' : PolyT (id : Answer → Answer))
  have hVF := hV.branch hF (PolyT.id' : PolyT (id : ValueQuery ⊕ FactorQuery → _))
  have hAll := hH.branch hVF (PolyT.id'.snd : PolyT (Prod.snd : OracleInput × S → S))
  exact ((BoundedRuns.ofFun (splitQuery_polyT c₀)).bind hAll).mono
    (fun _ _ _ h => ⟨_, rfl, h⟩)

theorem splitQuery_correct {c₀ c : ℕ} {g : OracleInput} {a : Answer}
    (hC : ∀ l, 1 ≤ l → Cst c₀ c l) (hg : (halfData c₀ c).oracle g = some a) :
    splitAnswer g.1.length (splitQuery c₀ g) a := by
  obtain ⟨hl, hans⟩ := oracle_eq_some hg
  obtain ⟨u, q⟩ := g
  let l := u.length
  let h := hF c₀ l
  have hc := hC l hl
  have hp : QueryContextValid l (pieceContext c₀ (u, q)) := contextValid rfl hc
  have abs_valid {s : ℤ} (hS : s ∈ ((halfData c₀ c).fam l).I) : |s| ≤ 2 * (h : ℤ) := by
    rw [halfData_indices, mem_Icc] at hS
    exact abs_le.mpr hS
  have he (w : List Bool) (hw : w.length = l) :
      ell h (toBits l w) = referencePartition h w := by
    unfold ell referencePartition
    rw [bitsOf_toBits hw]
  rcases q with q | q | q | q | q
  · have e := Option.some.inj hans
    change Sum.inl (((halfData c₀ c).fam l).d) = a at e
    rw [halfData_denominator] at e
    simpa only [splitAnswer, splitQuery, pieceContext, Prod.fst, Prod.snd, List.length_replicate,
      Sum.elim_inl] using e
  · have e := Option.some.inj hans
    change Sum.inr (((halfData c₀ c).fam l).I.sort) = a at e
    rw [halfData_indexList] at e
    simpa only [splitAnswer, splitQuery, pieceContext, Prod.fst, Prod.snd, List.length_replicate,
      Sum.elim_inr, Sum.elim_inl] using e
  · obtain ⟨tr, s⟩ := q
    simp only [Data.answer] at hans
    split at hans
    · rename_i hs
      have e := Option.some.inj hans
      change Sum.inl (((halfData c₀ c).cap l tr s : ℕ) : ℤ) = a at e
      rw [halfData_cap hc tr s (abs_valid hs)] at e
      simpa only [splitAnswer, splitQuery, pieceCap, pieceContext, Prod.fst, Prod.snd,
        List.length_replicate, Sum.elim_inr, Sum.elim_inl] using e
    · cases hans
  · obtain ⟨s, x, y, v₁, v₂⟩ := q
    simp only [Data.answer] at hans
    split at hans
    · rename_i hv
      obtain ⟨hs, hx, hy, hu, hv'⟩ := hv
      have e := Option.some.inj hans
      change Sum.inl (((halfData c₀ c).fam l).A s (toBits l x) (toBits l y)
        (toBits l v₁) (toBits l v₂)) = a at e
      rw [halfData_value hc s (abs_valid hs), he x hx, he y hy, he v₁ hu, he v₂ hv'] at e
      simp only [splitAnswer, splitQuery, Sum.elim_inr, Sum.elim_inl, valueQueryValid]
      refine ⟨⟨hl, hp, ?_, hx, hy, hu, hv'⟩, ?_⟩
      · simpa only [pieceContext, Prod.fst, List.length_replicate] using abs_valid hs
      · refine e.symm.trans ?_
        apply congrArg (Sum.inl : ℤ → Answer)
        unfold valueReference
        simp only [pieceContext, List.length_replicate]
        apply congrArg List.sum
        apply List.map_congr_left
        intro label _
        simp only [referenceValueTerm, List.length_replicate]
        rfl
    · cases hans
  · obtain ⟨⟨tr, side⟩, s, x, y, θ⟩ := q
    simp only [Data.answer] at hans
    split at hans
    · rename_i hf
      obtain ⟨hs, hx, hy, hθ⟩ := hf
      have e := Option.some.inj hans
      change Sum.inl ((halfData c₀ c).fn l tr side s (toBits l x, toBits l y) θ) = a at e
      rw [halfData_fn hl hc tr side s (abs_valid hs), he x hx, he y hy] at e
      simp only [splitAnswer, splitQuery, Sum.elim_inr, factorQueryValid]
      refine ⟨⟨hl, hp, ?_, hx, hy⟩, ?_⟩
      · simpa only [pieceContext, Prod.fst, List.length_replicate] using abs_valid hs
      · simpa only [factorReference, pieceContext, Prod.fst, Prod.snd, List.length_replicate] using e.symm
    · cases hans

theorem halfPieceMachine_computes {c₀ c : ℕ} (hC : ∀ l, 1 ≤ l → Cst c₀ c l) :
    ∃ (C p : ℕ), dataExponent c₀ c ≤ C ∧
      ComputesIn (halfPieceMachine c₀) (halfData c₀ c) C (fun l => (2 * l) ^ p) := by
  obtain ⟨d, R, hR, hm, hr⟩ := halfPieceMachine_bounded c₀
  let e := dataExponent c₀ c
  let q n := (2 * n) ^ e + 14 * n + 2 * (e * n) + 11
  have hp : PB q := ((((PB.const 2).mul PB.id').pow e).add ((PB.const 14).mul PB.id')).add
    (((PB.const 2).mul ((PB.const e).mul PB.id')) |>.add (PB.const 11))
  obtain ⟨p, hp'⟩ := pb_le_width_power (hR.comp hp)
  refine ⟨max d e, p, le_max_right _ _, fun g a hg => ?_⟩
  have hl := (oracle_eq_some hg).1
  have hrun := hr g.1.length hl g a (splitQuery_correct hC hg)
  exact hrun.mono (steps_le_of_le _ (le_max_left _ _))
    ((hm ((halfData_is hC).size_question_le hg)).trans (hp' _ hl))

end DLP.Space
