/-
Uses the query dispatch and padded data of PiecesCounted/Padded.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
module

public import DLP.Space.PieceOracle
public import PiecesCounted.Padded
public import PiecesCounted.Half
import PiecesCounted.Basic
import PiecesCounted.Sizes
import PiecesCounted.PaddedData
import GeneralPieces.Main

@[expose] public section

namespace DLP.Space

open Groundwork ClauseBound.Alg PiecesCounted

def headerTest (g : List Unit × Question) : Bool :=
  g.2.elim (fun _ => true) fun q =>
    q.elim (fun _ => true) fun q =>
      q.elim (fun _ => true) (fun _ => false)

/-- Queries for the denominator, the index list, and one factorization cap. -/
def HeaderQuery (g : List Unit × Question) : Prop := headerTest g = true

private theorem headerTest_poly : PolyT headerTest := by
  unfold headerTest
  fun_prop

def headerAnswer (P : PiecesF) (shift : ℕ → ℤ) (g : List Unit × Question) : Answer :=
  answerOf { P with top := fun _ => 0, bot := fun _ => 0 } (fun _ => 0) shift (g, [])

/-- The three metadata branches of the ETH pieces oracle need no padding. -/
def pieceHeaderMachine (P : PiecesF) (shift : ℕ → ℤ) : Stepped (List Unit × Question) Answer :=
  Stepped.ofFun (headerAnswer P shift)

theorem pieceHeaderMachine_poly {ρ : ℝ} {c : ℕ} {P : PiecesF}
    {A : (lam : ℕ) → ℕ → Pieces.Four lam} {val : AppRunningTime.ValQ → ℤ} {shift : ℕ → ℤ}
    (hP : AppRunningTime.IsPieces ρ c P A val)
    (hshift : PolyT fun u : List Unit => shift u.length) :
    Nonempty (IsPolyT (pieceHeaderMachine P shift)) := by
  have h := answer_polyT
    (dF := fun u => P.d 0 u.length) (rg := fun u => List.range (P.cnt 0 u.length))
    (capF := fun p => P.cap p.1 0 p.2.1.length p.2.2)
    (sh := fun u => shift u.length)
    (top := fun _ => 0) (bot := fun _ => 0) (val := fun _ => 0)
    hP.time_d (PolyT.range hP.time_cnt) hP.time_cap.poly hshift
    (PolyT.const 0) (PolyT.const 0) (PolyT.const 0)
  exact ⟨IsPolyT.ofFun (h.comp (g := fun g : List Unit × Question => (g, ([] : List Unit)))
    (by fun_prop))⟩

private theorem headerAnswer_eq {P : PiecesF} {A : (lam : ℕ) → ℕ → Pieces.Four lam}
    {c : ℕ} {shift : ℕ → ℤ} {g : List Unit × Question} {a : Answer}
    (hhead : HeaderQuery g) (hg : (ofPadded P A c shift).oracle g = some a) :
    headerAnswer P shift g = a := by
  obtain ⟨_, ha⟩ := oracle_eq_some hg
  obtain ⟨u, q⟩ := g
  rcases q with q | q | q | q | q
  · exact Option.some.inj ha
  · obtain rfl := Option.some.inj ha
    exact congrArg Sum.inr (sort_image_shift _ _).symm
  · simp only [Data.answer] at ha
    split at ha
    · obtain rfl := Option.some.inj ha
      obtain ⟨tr, i⟩ := q
      cases tr <;> rfl
    · cases ha
  · cases hhead
  · cases hhead

theorem pieceHeaderMachine_runs {ρ : ℝ} {c : ℕ} {P : PiecesF}
    {A : (lam : ℕ) → ℕ → Pieces.Four lam} {shift : ℕ → ℤ}
    (hD : (ofPadded P A c shift).Is ρ c) {g : List Unit × Question} {a : Answer}
    (hhead : HeaderQuery g) (hg : (ofPadded P A c shift).oracle g = some a) :
    (pieceHeaderMachine P shift).Runs g 1 ((2 * g.1.length) ^ (2 * c + 7)) a := by
  let X := 2 * g.1.length
  let n := 2 * c + 2
  let V := X ^ n
  have hlam := (oracle_eq_some hg).1
  have hX : 2 ≤ X := by omega
  have hXle : X ≤ V := Nat.le_self_pow (by dsimp [n]; omega) _
  have hV : 2 ≤ V := hX.trans hXle
  have hc : X ^ c ≤ V := Nat.pow_le_pow_right (by omega) (by dsimp [n]; omega)
  have hcc : X ^ c * X ^ c ≤ V := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by dsimp [n]; omega)
  have hclam : c * g.1.length ≤ V := by
    have hcn : c ≤ X ^ c := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX _)
    exact (Nat.mul_le_mul hcn (by omega : g.1.length ≤ X)).trans
      (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by dsimp [n]; omega))
  have hq := hD.size_question_le hg
  change size g ≤ X ^ c + 14 * g.1.length + 2 * (c * g.1.length) + 11 at hq
  have ha := hD.size_answer_le hg
  change size a ≤ X ^ c * (X ^ c + 2) + (c * g.1.length + 4 * g.1.length) + 2 at ha
  rw [Nat.mul_add] at ha
  have hxle : g.1.length ≤ V := by omega
  have htotal : max (size g) (size a) + 1 ≤ 32 * V := by omega
  have hp : 32 * V ≤ X ^ (2 * c + 7) := by
    calc
      32 * V ≤ X ^ 5 * V := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX 5)
      _ = X ^ (2 * c + 7) := by
        change X ^ 5 * X ^ (2 * c + 2) = _
        rw [← pow_add]
        congr 1
        omega
  have hrun := Stepped.ofFun_runs (headerAnswer P shift) g
  rw [headerAnswer_eq hhead hg] at hrun
  exact hrun.mono le_rfl (htotal.trans hp)

/-- Denominators, shifted index lists and caps for the actual Theorem B data
are available in one counted operation and polynomial room. -/
theorem exists_halfPieceHeaders :
    ∃ (c : ℕ) (D : PiecesCounted.Data) (M : Stepped (List Unit × Question) Answer),
      D.Is (1 / Real.sqrt 2) c ∧ Nonempty (IsPolyT M) ∧
        ∀ (g : List Unit × Question) (a : Answer), HeaderQuery g → D.oracle g = some a →
          M.Runs g 1 ((2 * g.1.length) ^ (2 * c + 7)) a := by
  obtain ⟨c, P, A, val, hP, _⟩ := AppRunningTime.thmHalfPieces
  have hs : ∀ lam, 1 ≤ lam →
      |halfShift P lam| + (2 * lam) ^ c < 2 ^ (2 * lam) ^ c := by
    intro lam hl
    have h := half_add_lt (hP.card lam hl) (Nat.pow_pos (by omega))
    rw [halfShift, abs_neg, Nat.abs_cast]
    exact_mod_cast h
  let D := ofPadded P A c (halfShift P)
  refine ⟨c, D, pieceHeaderMachine P (halfShift P), ofPadded_is hP hs,
    pieceHeaderMachine_poly hP (neg_half_polyT hP.time_cnt.poly), ?_⟩
  exact fun _ _ hhead hg => pieceHeaderMachine_runs (ofPadded_is hP hs) hhead hg

/-- Combining the metadata machine with a certified evaluator of the value and
factor branches gives a complete oracle evaluator with polynomial room. -/
theorem completePiecesIn {c p q : ℕ}
    {D : PiecesCounted.Data} {headers entries : Stepped (List Unit × Question) Answer}
    (hH : Nonempty (IsPolyT headers)) (hE : Nonempty (IsPolyT entries))
    (hheaders : ∀ g a, HeaderQuery g → D.oracle g = some a →
      headers.Runs g 1 ((2 * g.1.length) ^ q) a)
    (hentries : ∀ g a, ¬ HeaderQuery g → D.oracle g = some a →
      entries.Runs g (steps c g.1.length) ((2 * g.1.length) ^ p) a) :
    ∃ (p' : ℕ) (Alg : Stepped (List Unit × Question) Answer),
      Nonempty (IsPolyT Alg) ∧ ComputesIn Alg D c (fun lam => (2 * lam) ^ p') := by
  obtain ⟨hH⟩ := hH
  obtain ⟨hE⟩ := hE
  refine ⟨max p q + 1, Stepped.ite headerTest headers entries, ⟨IsPolyT.ite headerTest_poly⟩, ?_⟩
  intro g a hg
  have hlam := (oracle_eq_some hg).1
  let X := 2 * g.1.length
  have hX : 2 ≤ X := by omega
  have hR : X ^ max p q + 1 ≤ X ^ (max p q + 1) := by
    have h1 : 1 ≤ X ^ max p q := Nat.pow_pos (by omega)
    rw [pow_succ]
    have := Nat.mul_le_mul_left (X ^ max p q) hX
    omega
  have ht : 1 ≤ steps c g.1.length := Nat.one_le_two_pow
  by_cases h : HeaderQuery g
  · have hr := Stepped.ite_runs_true (N := entries) h (hheaders g a h hg)
    have hs := Nat.pow_le_pow_right (by omega : 0 < X) (le_max_right p q)
    exact hr.mono ht ((Nat.add_le_add_right hs 1).trans hR)
  · have hfalse : headerTest g = false := Bool.eq_false_of_not_eq_true h
    have hr := Stepped.ite_runs_false (M := headers) hfalse (hentries g a h hg)
    have hs := Nat.pow_le_pow_right (by omega : 0 < X) (le_max_left p q)
    exact hr.mono le_rfl ((Nat.add_le_add_right hs 1).trans hR)

end DLP.Space
