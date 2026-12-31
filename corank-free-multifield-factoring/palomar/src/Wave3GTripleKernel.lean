/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorLaw
public import Batteries.Tactic.OpenPrivate
public import EvaluationKernel
import all EvaluationKernel

public section

noncomputable section
namespace Wave3GTripleKernel

open Polynomial EvaluationKernel CoefficientFibres
open scoped Polynomial Classical

open private otherPoint from EvaluationKernel

structure PrimitivePoint where
  a : ℤ
  b : ℤ
  u : ℤ
  v : ℤ
  nonzero : b ≠ 0
  bezout : u*a + v*b = 1

@[expose] def separate (p q : PrimitivePoint) : Prop := p.a*q.b-q.a*p.b ≠ 0

@[expose] def lines (p q r : PrimitivePoint) : ℤ[X] :=
  line p.a p.b * line q.a q.b * line r.a r.b

theorem kernel (p q r : PrimitivePoint) (pq : separate p q) (pr : separate p r)
    (qr : separate q r) (f : ℤ[X]) :
    (atPoint p.a p.b f = 0 ∧ atPoint q.a q.b f = 0 ∧ atPoint r.a r.b f = 0) ↔
      lines p q r ∣ f := by
  constructor
  · rintro ⟨atP, atQ, atR⟩
    obtain ⟨g, rfl⟩ :=
      (twoPointKernel p.a p.b q.a q.b p.u p.v q.u q.v p.nonzero q.nonzero p.bezout q.bezout pq f).mp
        ⟨atP, atQ⟩
    have nP := otherPoint p.a p.b r.a r.b r.nonzero pr
    have nQ := otherPoint q.a q.b r.a r.b r.nonzero qr
    have gR : atPoint r.a r.b g = 0 := by
      unfold atPoint at atR nP nQ ⊢
      simp only [eval₂_mul] at atR
      exact (mul_eq_zero.mp atR).resolve_left (mul_ne_zero nP nQ)
    obtain ⟨h, rfl⟩ := (lineDivides r.a r.b r.u r.v r.nonzero r.bezout g).mpr gR
    exact ⟨h, by dsimp only [lines]; ring⟩
  · rintro ⟨g, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (lineDivides p.a p.b p.u p.v p.nonzero p.bezout _).mp
        ⟨line q.a q.b * line r.a r.b * g, by dsimp only [lines]; ring⟩
    · exact (lineDivides q.a q.b q.u q.v q.nonzero q.bezout _).mp
        ⟨line p.a p.b * line r.a r.b * g, by dsimp only [lines]; ring⟩
    · exact (lineDivides r.a r.b r.u r.v r.nonzero r.bezout _).mp
        ⟨line p.a p.b * line q.a q.b * g, by dsimp only [lines]; ring⟩

private theorem nonzero (p q r : PrimitivePoint) : lines p q r ≠ 0 :=
  mul_ne_zero (mul_ne_zero (lineNonzero p.a p.b p.nonzero) (lineNonzero q.a q.b q.nonzero))
    (lineNonzero r.a r.b r.nonzero)

private theorem degree (p q r : PrimitivePoint) : (lines p q r).natDegree = 3 := by
  unfold lines
  rw [natDegree_mul (mul_ne_zero (lineNonzero p.a p.b p.nonzero) (lineNonzero q.a q.b q.nonzero))
    (lineNonzero r.a r.b r.nonzero),
    natDegree_mul (lineNonzero p.a p.b p.nonzero) (lineNonzero q.a q.b q.nonzero),
    degreeLine _ _ p.nonzero, degreeLine _ _ q.nonzero, degreeLine _ _ r.nonzero]

@[expose] def sameValues {k : ℕ} (p q r : PrimitivePoint) (base c : Fin k → ℤ) : Prop :=
  atPoint p.a p.b (pack c) = atPoint p.a p.b (pack base) ∧
  atPoint q.a q.b (pack c) = atPoint q.a q.b (pack base) ∧
  atPoint r.a r.b (pack c) = atPoint r.a r.b (pack base)

@[expose] def param {n : ℕ} (p q r : PrimitivePoint) (base : Fin (n+3) → ℤ) (z : Fin n → ℤ) :
    Fin (n+3) → ℤ := fun i => (pack base + lines p q r * pack z).coeff i

theorem param_poly {n : ℕ} (p q r : PrimitivePoint) (base : Fin (n+3) → ℤ) (z : Fin n → ℤ) :
    pack (param p q r base z) = pack base + lines p q r * pack z := by
  apply packPolynomial
  apply (degree_add_le _ _).trans_lt
  apply max_lt (packDegree base)
  apply (degree_mul_le _ _).trans_lt
  rw [degree_eq_natDegree (nonzero p q r), degree]
  have h := packDegree z
  have ht : (3 : WithBot ℕ) ≠ ⊥ := by decide
  simpa only [Nat.cast_ofNat, Nat.cast_add, add_comm] using WithBot.add_lt_add_left ht h

/-- The integral fibre of three distinct evaluations uses exactly the
triple linear kernel. -/
theorem chart {n : ℕ} (p q r : PrimitivePoint) (pq : separate p q) (pr : separate p r)
    (qr : separate q r) (base c : Fin (n+3) → ℤ) :
    sameValues p q r base c ↔ ∃! z : Fin n → ℤ, param p q r base z = c := by
  have fibre : sameValues p q r base c ↔ lines p q r ∣ pack c-pack base := by
    rw [← kernel p q r pq pr qr]
    simp only [sameValues, atPoint, eval₂_sub, sub_eq_zero]
  rw [fibre]
  constructor
  · rintro ⟨g,hg⟩
    have gd : g.degree < n := by
      have small := (degree_sub_le (pack c) (pack base)).trans_lt (max_lt (packDegree _) (packDegree _))
      rw [hg] at small
      by_cases zero : g = 0
      · simp [zero]
      rw [degree_eq_natDegree (mul_ne_zero (nonzero p q r) zero), natDegree_mul (nonzero p q r) zero,
        degree p q r, Nat.cast_lt] at small
      rw [degree_eq_natDegree zero, Nat.cast_lt]
      omega
    let z : Fin n → ℤ := fun i => g.coeff i
    have packed : pack z = g := packPolynomial _ _ gd
    have e : pack base + lines p q r * pack z = pack c := by rw [packed, ←hg]; abel
    refine ⟨z, ?_, ?_⟩
    · funext i
      exact (congrArg (fun F : ℤ[X] => F.coeff i) e).trans (packCoeff c i)
    · intro y hy
      have py := congrArg pack hy
      rw [param_poly, ←e] at py
      have hz := mul_left_cancel₀ (nonzero p q r) (add_left_cancel py)
      funext i
      simpa only [packCoeff] using congrArg (fun F : ℤ[X] => F.coeff i) hz
  · rintro ⟨z,h,_⟩
    refine ⟨pack z, ?_⟩
    rw [←h, param_poly]
    abel

end Wave3GTripleKernel

#print axioms Wave3GTripleKernel.kernel
#print axioms Wave3GTripleKernel.chart
