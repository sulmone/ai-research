module

public import DLP.Space.ModeEvaluatorSpec
public import DLP.Space.ModeEvaluatorPoly

@[expose] public section

set_option maxHeartbeats 1000000

namespace DLP.Space

open Finset MvPolynomial AppHalfPieces Groundwork Groundwork.Prog
open GeneralPieces (ptn toPNats)

/-- Each outer iteration calls the coefficient machine on a smaller
mixed-radix grid. Its workspace depends polynomially on the encoded
operator input. -/
theorem modeMachine_runs_grid :
    ∃ room, PB room ∧ ∀ a : ModeInput,
      let N := gridRadix (modeBounds a)
      modeMachine.Runs a (N * (2 * N + 5)) (room (size a))
        (∑ j ∈ range N, modeTermValue a j) := by
  obtain ⟨r, hr, hmr, hrun⟩ := homogeneousCoefficient_runs
  obtain ⟨hcoef⟩ := homogeneousCoefficient_poly
  obtain ⟨hterm⟩ := modeGridTerm_poly
  obtain ⟨out, hout, hmout, hout_le⟩ := integer_output_size (M := homogeneousCoefficient)
  obtain ⟨termOut, htermOut, _, htermOut_le⟩ := integer_output_size (M := modeGridTerm)
  obtain ⟨b, hb, _, hb_le⟩ := poly_size_bound (gridRadix_polyT.comp modeBounds_polyT)
  have hinput : PolyT fun q : ModeInput × ℕ => modeCoefficientInput q.1 q.2 := modeCoefficientInput_polyT
  obtain ⟨prep, hprep, hmprep, hprep_le⟩ := poly_size_bound hinput
  let finish (q : (ModeInput × ℕ) × ℤ) := q.2 * modeAction q.1.1 q.1.2
  have hfinish : PolyT finish := by
    have h := modeAction_polyT.comp (g := fun q : (ModeInput × ℕ) × ℤ => q.1) (by fun_prop)
    unfold finish
    fun_prop
  obtain ⟨post, hpost, hmpost, hpost_le⟩ := poly_size_bound hfinish
  let J n := n + b n
  let R n := r (prep (J n))
  let Z n := J n + out (R n)
  let S n := J n + R n + Z n + post (Z n) + 2
  let room n := n + 2 * b n + S n + termOut (S n) + 1
  have hJ : PB J := PB.id'.add hb
  have hR : PB R := hr.comp (hprep.comp hJ)
  have hZ : PB Z := hJ.add (hout.comp hR)
  have hS : PB S := ((((hJ.add hR).add hZ).add (hpost.comp hZ)).add (PB.const 2))
  refine ⟨room, ((((PB.id'.add ((PB.const 2).mul hb)).add hS).add (htermOut.comp hS)).add
    (PB.const 1)), fun a => ?_⟩
  let n := size a
  let N := gridRadix (modeBounds a)
  have hN : size N ≤ b n := hb_le a
  have hterm_run (j : ℕ) (hj : j < N) :
      modeGridTerm.Runs (a, j) (2 * N + 4) (S n) (modeTermValue a j) := by
    let p := modeCoefficientInput a j
    let z := (formProduct p).coeff (targetExponent p)
    have hjS : size j ≤ size N := by
      simp only [size_nat]
      exact Nat.succ_le_succ (Nat.size_le_size hj.le)
    have hJ' : size (a, j) ≤ J n := by rw [size_prod]; exact Nat.add_le_add_left (hjS.trans hN) _
    have hR' : r (size p) ≤ R n := hmr ((hprep_le (a, j)).trans (hmprep hJ'))
    have hZ' : size ((a, j), z) ≤ Z n := by
      rw [size_prod]
      exact Nat.add_le_add hJ' ((hout_le _ _ _ _ (hrun p)).trans (hmout hR'))
    have hN' : gridCount (targetExponent p) ≤ N := by
      unfold p modeCoefficientInput
      rw [encodeCoefficient_count]
      exact gridDigits_radix_le _ _
    let select (q : ModeInput × ℕ) := modeCoefficientInput q.1 q.2
    let left := Stepped.mapIn select homogeneousCoefficient
    have hleft : left.Runs (a, j) (2 * N + 2) (R n) z :=
      Stepped.mapIn_runs (f := select)
        ((hrun p).mono (by omega : 2 * gridCount (targetExponent p) + 2 ≤ 2 * N + 2) hR')
    have hright := Stepped.ofFun_runs finish ((a, j), z)
    have hbind := Stepped.bind_runs (M := left) (N := Stepped.ofFun finish) hleft hright
    exact hbind.mono (by omega) (by
      have hpost' := (hpost_le ((a, j), z)).trans (hmpost hZ')
      change max (size (a, j) + R n)
        (max (size ((a, j), z)) (size (finish ((a, j), z))) + 1) + 1 ≤ S n
      dsimp only [S]
      omega)
  have h := sumRange_runs_bounded (N := fun a : ModeInput => gridRadix (modeBounds a))
    (M := modeGridTerm) a (modeTermValue a) (2 * N + 4) (S n) (termOut (S n))
    hterm_run (fun j hj => htermOut_le _ _ _ _ (hterm_run j hj))
  exact h.mono le_rfl (by
    change n + 2 * size N + S n + termOut (S n) + 1 ≤ n + 2 * b n + S n + termOut (S n) + 1
    omega)

/-- The monomial evaluator is certified for the signed-mode window of
display (47), with a uniform single-exponential step allowance and
polynomial-space bound in its explicit input size. -/
theorem modeMachine_runs :
    ∃ c room, PB room ∧ ∀ lam, 1 ≤ lam → ∀ a : ModeInput,
      (∀ n ∈ a.2.1, 0 < n ∧ n ≤ a.1.length) →
      ClauseBound.Boson.Pos a.2.2.2.1 → ClauseBound.Boson.Pos a.2.2.2.2 →
      a.2.2.2.1.sum ≤ 4 * hOf lam → a.2.2.2.2.sum ≤ 4 * hOf lam →
      (a.2.2.2.2.sum : ℤ) + |a.2.2.1| ≤ a.1.length →
      ∃ z : ℤ, modeMachine.Runs a (2 ^ (c * lam)) (room (size a)) z ∧
        (z : ℚ) = coef (ptn a.2.2.2.1) (opMon (toPNats a.2.1) a.2.2.1 (tpow (ptn a.2.2.2.2))) := by
  obtain ⟨r, hr, hrun⟩ := modeMachine_runs_grid
  obtain ⟨c, hc⟩ := modeRadix_halfPieces_time
  refine ⟨2 * c + 3, r, hr, fun lam hlam a hm hπ hσ hwπ hwσ hM => ?_⟩
  let N := gridRadix (modeBounds a)
  let T := 2 ^ (c * lam)
  have hN : N ≤ T := hc lam hlam a hπ hσ hwπ hwσ
  have hT : 1 ≤ T := Nat.one_le_two_pow
  have htime : N * (2 * N + 5) ≤ 2 ^ ((2 * c + 3) * lam) := calc
    _ ≤ T * (T * 8) := Nat.mul_le_mul hN (by omega)
    _ ≤ T * (T * 2 ^ (3 * lam)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (show 2 ^ 3 ≤ 2 ^ (3 * lam) from Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    _ = _ := by dsimp [T]; simp only [← pow_add]; congr 1; ring
  exact ⟨_, (hrun a).mono htime le_rfl, modeTermSum_eq a hm hπ hσ (by
    rwa [GeneralPieces.Half.wt_ptn hσ])⟩

end DLP.Space
