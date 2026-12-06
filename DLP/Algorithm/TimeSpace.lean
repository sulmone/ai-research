module

public import DLP.Algorithm.Outer
import all DLP.Engine

@[expose] public section

namespace DLP.Algorithm

open Groundwork Groundwork.Prog DLP.Net DLP.Engine Turing
open Levels.Gen (K)

-- These three M9 estimates are private in the pinned upstream source.
open private DLP.Engine.root_time_bound DLP.Engine.room_exp_of_poly
  DLP.Engine.family_poly_room from DLP.Engine

set_option maxHeartbeats 1000000

noncomputable def expBound (a : ℝ) (b : ℕ) : ℝ := 2 ^ (a * rate b)

private theorem exp_mono {a A : ℝ} (h : a ≤ A) {b : ℕ} (hb : 2 ≤ b) :
    expBound a b ≤ expBound A b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) <|
    mul_le_mul_of_nonneg_right h (rate_pos (by exact_mod_cast hb)).le

private theorem exp_nonneg (a : ℝ) (b : ℕ) : 0 ≤ expBound a b := by
  unfold expBound
  positivity

private theorem polynomial_rate (c d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ b : ℕ, 2 ≤ b → (↑(c * (b + 1) ^ d) : ℝ) ≤ expBound A b := by
  obtain ⟨a, ha, h⟩ := log_cost_le
  let q := c + d + 1
  obtain ⟨A, hA, hB⟩ := host_cost_le q a ha.le
  refine ⟨A, hA, fun b hb => ?_⟩
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hl : Real.logb 2 b ≤ a * rate b :=
    (le_mul_of_one_le_left (log_one_le hb' |>.trans' (by norm_num))
      (Real.one_le_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 399 / 400))).trans (h b hb')
  have hbit : (b : ℝ) ≤ expBound a b := by
    unfold expBound
    calc
      (b : ℝ) = 2 ^ Real.logb 2 b := (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hl
  have hpoly : c * (b+1)^d ≤ q * (0+1) * (b+0+1)^q := by
    simp only [Nat.zero_add, Nat.add_zero, Nat.mul_one]
    exact Nat.mul_le_mul (by unfold q; omega)
      (Nat.pow_le_pow_right (by omega) (by unfold q; omega))
  exact (by exact_mod_cast hpoly : (↑(c * (b + 1) ^ d) : ℝ) ≤ ↑(q * (0+1) * (b+0+1)^q)).trans
    (hB b hb' b 0 0 hbit (by simpa [expBound] using exp_nonneg a b) (by simpa [expBound] using exp_nonneg a b))

private theorem width_pos (i : Input) : 1 ≤ i.width := by
  have h := i.limit_lt
  have hp := i.limit_pos
  by_contra! hn
  have he : i.width = 0 := by omega
  simp [he] at h
  omega

variable {M : Type} [Enc M] [HasSize M] [Carried M] {E : MultiplierEvaluator M}
    {L : IntervalLayout M E} (F : PrefixCodec L)

private theorem control_poly :
    ∃ c d : ℕ, ∀ i : Input,
      2 * i.width + 1 ≤ c * (i.width + 1)^d ∧
      7 * (F.encode i).length + 7 * i.width + 15 ≤ c * (i.width + 1)^d := by
  obtain ⟨c, d, h⟩ := F.input_length
  refine ⟨7*c+22, max 1 d, fun i => ?_⟩
  let u := (i.width + 1) ^ max 1 d
  have h₁ : i.width + 1 ≤ u := by
    dsimp [u]
    simpa using Nat.pow_le_pow_right (by omega : 0 < i.width + 1) (le_max_left 1 d)
  have h₂ : (F.encode i).length ≤ c * u :=
    (h i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..)))
  change _ ≤ (7*c+22)*u ∧ _ ≤ (7*c+22)*u
  constructor <;> nlinarith only [h₁, h₂]

private theorem control_rate (a : ℝ) (_ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧ ∀ i (T R : ℕ), 2 ≤ i.width →
      (T : ℝ) ≤ expBound a i.width → (R : ℝ) ≤ expBound a i.width →
      ((F.encode i).length : ℝ) ≤ expBound A i.width ∧
      (↑((2 * i.width + 1) * (T + 1)) : ℝ) ≤ expBound A i.width ∧
      (↑(6 * (F.encode i).length + 7 * i.width + R + 14) : ℝ) ≤ expBound A i.width := by
  obtain ⟨c, d, hc⟩ := control_poly F
  obtain ⟨p, hp, hpoly⟩ := polynomial_rate c d
  let e := max p a
  have he : 0 < e := hp.trans_le (le_max_left ..)
  obtain ⟨A, hA, hhost⟩ := host_cost_le 1 e he.le
  refine ⟨A, hA, fun i T R hb ht hr => ?_⟩
  let u := c * (i.width + 1)^d
  have huge : (u : ℝ) ≤ expBound e i.width := (hpoly _ hb).trans (exp_mono (le_max_left ..) hb)
  have hT := ht.trans (exp_mono (le_max_right p a) hb)
  have hR := hr.trans (exp_mono (le_max_right p a) hb)
  have hb' : (2 : ℝ) ≤ i.width := by exact_mod_cast hb
  have htr := hhost i.width hb' u T 0 huge hT (by simpa [expBound] using exp_nonneg e i.width)
  have hsr := hhost i.width hb' u R 0 huge hR (by simpa [expBound] using exp_nonneg e i.width)
  simp only [Nat.one_mul, Nat.add_zero, pow_one] at htr hsr
  have hn := (hc i).2
  have htime : (2 * i.width + 1) * (T + 1) ≤ (T + 1) * (u + 1) := by
    rw [mul_comm (2 * i.width + 1)]
    exact Nat.mul_le_mul_left _ ((show 2 * i.width + 1 ≤ u from (hc i).1).trans (Nat.le_succ _))
  have hspace : 6 * (F.encode i).length + 7 * i.width + R + 14 ≤ (R + 1) * (u + 1) := by
    have h := Nat.le_mul_of_pos_right (n := R) (m := u + 1) (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    change 7 * (F.encode i).length + 7 * i.width + 15 ≤ u at hn
    omega
  have hlen : (F.encode i).length ≤ (R + 1) * (u + 1) := by
    have h := Nat.le_mul_of_pos_left (n := u + 1) (m := R + 1) (by omega)
    change 7 * (F.encode i).length + 7 * i.width + 15 ≤ u at hn
    omega
  exact ⟨(by exact_mod_cast hlen : ((F.encode i).length : ℝ) ≤ _).trans hsr,
    (by exact_mod_cast htime : (↑((2 * i.width + 1) * (T + 1)) : ℝ) ≤ _).trans htr,
    (by exact_mod_cast hspace : (↑(6 * (F.encode i).length + 7 * i.width + R + 14) : ℝ) ≤ _).trans hsr⟩

private theorem counting_room_time {x₀ C₀ : ℕ} {S : CliqueMachine}
    (hS : CliqueSolver S x₀ C₀ (fun l L B => ⌊cliqueCost x₀ C₀ l L B⌋₊))
    (hL : L.family.Certified x₀) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x, L.valid x →
      (↑⌊cliqueCost x₀ C₀ (level x₀ (L.family.mass x))
        (L.family.rootLabel x₀ x) (L.family.rootBits x₀ x)⌋₊ : ℝ) ≤
        expBound a (paddedMass x₀ (L.family.mass x)) := by
  obtain ⟨A, d, hb⟩ := hL.cost
  obtain ⟨a, ha, hbound⟩ := DLP.Engine.root_time_bound x₀ C₀ 0 A d hS.levelZero
  refine ⟨a, ha.le, fun x hx => ?_⟩
  obtain ⟨hk, hkn, hnk⟩ := plan_bounds hS.levelZero (L.family.mass x)
  have hn : 2 ≤ paddedMass x₀ (L.family.mass x) :=
    hk.trans ((Nat.le_self_pow (by decide : 40 ≠ 0) _).trans hkn)
  have he := (plan_spec hS.levelZero (L.family.mass x)).1
  have hN := hL.given x hx
  obtain ⟨_, hClique, _, _⟩ := hbound _ _ _ _ _ _ _ _ _ _ _ hn he hkn hnk.le rfl
    hN.1.is.P_pos hN.1.is.B_pos (hb x hx)
  exact (Nat.floor_le (by unfold cliqueCost CliqueLevels.bound; positivity)).trans hClique

private theorem counting_room_polynomial {x₀ : ℕ} {room : ℕ → ℕ → ℕ → ℕ}
    (hx₀ : 18 ≤ x₀) (hL : L.family.Certified x₀) (hroom : PolynomialCliqueRoom x₀ room)
    (C₁ : ℕ) :
    ∃ c d : ℕ, ∀ x, L.valid x → runRoom L.family x₀ C₁ room x ≤ c * (L.interval x).b ^ d := by
  obtain ⟨d, hd⟩ := DLP.Engine.family_poly_room hx₀ L.family hL hroom C₁
  obtain ⟨D, hs⟩ := hL.size
  let c := K x₀ 0 ^ 40 + D
  refine ⟨c^d, d, fun x hx => ?_⟩
  have ⟨hb, hm⟩ := hs x hx
  have hpad : paddedMass x₀ (L.family.mass x) ≤ c * (L.interval x).b := by
    change 2 ≤ (L.interval x).b at hb
    unfold paddedMass
    exact max_le
      ((Nat.le_add_right _ D).trans (Nat.le_mul_of_pos_right _ (by omega)))
      (hm.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  rw [← mul_pow]
  exact (show runRoom L.family x₀ C₁ room x ≤ x.length + runRoom L.family x₀ C₁ room x + 1 by omega).trans
    ((hd x hx).trans (Nat.pow_le_pow_left hpad d))

def output (F : PrefixCodec L) (N : TM2ComputableAux Bool Bool) (i : Input) (t : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime N.tm ((F.encode i).map N.inputAlphabet.invFun)
    (some ((PrefixCodec.answerBits i.log).map N.outputAlphabet.invFun)) t)

/-- The uniform Tier 1 machine, relative to the interval layout and binary codec. -/
theorem time_tm2 :
    ∃ (N : TM2ComputableAux Bool Bool) (A : ℝ), 0 < A ∧ (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ i : Input, ∃ t : ℕ, output F N i t ∧ (2 ≤ i.width → (t : ℝ) ≤ expBound A i.width) := by
  obtain ⟨x₀, C₀, S, hS⟩ := exists_cliqueSolver
  let room := fun l L B => ⌊cliqueCost x₀ C₀ l L B⌋₊
  let P := L.family
  let hP := L.certified hS.levelZero
  let N := Engine.machine S x₀ P.procs P.oracle P.mass P.context
  obtain ⟨hpoly⟩ := machine_poly hS P.procs P.oracle hP.procs hP.oracle hP.mass hP.context
  let : IsPolyT N := hpoly
  let := F.machine_poly N
  obtain ⟨H, q, hf, hh⟩ := @CountKSat.exists_tmW (F.machine N) _
  obtain ⟨C₁, a, ha, hr⟩ := family_runs_with_rates hS P hP (counting_room_time hS hP)
  obtain ⟨r, hrr, hcost⟩ := control_rate F a ha
  obtain ⟨A, hA, hHost⟩ := host_cost_le q r hrr.le
  refine ⟨H, A, hA, hf, fun i => ?_⟩
  let W := ⌊expBound a i.width⌋₊
  have hRun := F.runs N i (T := W) (R := W) (by
    intro hb hh m hm
    let x := F.request (F.encode i, m)
    have hv := F.request_valid i hb hh m hm
    have hw := F.request_width i hb hh m hm
    obtain ⟨T, run, hT, hR, hlen⟩ := hr x hv
    change (L.interval x).b = i.width at hw
    exact run.mono (Nat.le_floor (by simpa [P, IntervalLayout.family, expBound, hw] using hT))
      (Nat.le_floor (by simpa [P, IntervalLayout.family, expBound, hw] using hR)))
  refine ⟨_, hh _ _ _ _ hRun, fun hb => ?_⟩
  have hW : (W : ℝ) ≤ expBound a i.width := Nat.floor_le (exp_nonneg a _)
  obtain ⟨hL, hT, hS⟩ := hcost i W W hb hW hW
  exact hHost i.width (by exact_mod_cast hb) _ _ _ hL hT hS

/-- The same Tier 2 machine satisfies the time bound and the stack-cell bound.
The premises are the M9 solver, polynomial clique room, and T2a's space host. -/
theorem time_space_tm2 {x₀ C₀ : ℕ} {S : CliqueMachine} {room : ℕ → ℕ → ℕ → ℕ}
    (solver : CliqueSolver S x₀ C₀ room) (hroom : PolynomialCliqueRoom x₀ room) (host : SpaceHost) :
    ∃ (N : TM2ComputableAux Bool Bool) (A : ℝ) (c d : ℕ), 0 < A ∧
      (∀ k, Finite (N.tm.Γ k)) ∧ ∀ i : Input, FitsCells N (F.encode i) (c * i.width ^ d) ∧
        ∃ t : ℕ, output F N i t ∧ (2 ≤ i.width → (t : ℝ) ≤ expBound A i.width) := by
  let P := L.family
  let hP := L.certified solver.levelZero
  let N := Engine.machine S x₀ P.procs P.oracle P.mass P.context
  obtain ⟨hpoly⟩ := machine_poly solver P.procs P.oracle hP.procs hP.oracle hP.mass hP.context
  let : IsPolyT N := hpoly
  let := F.machine_poly N
  obtain ⟨H, q, p, hf, hh⟩ := @host (F.machine N) _
  obtain ⟨C₁, a, ha, hr⟩ := family_runs_with_rates solver P hP
    (DLP.Engine.room_exp_of_poly solver.levelZero P hP hroom)
  obtain ⟨u, v, hroom'⟩ := counting_room_polynomial solver.levelZero hP hroom C₁
  obtain ⟨r, hrr, hcost⟩ := control_rate F a ha
  obtain ⟨A, hA, hHost⟩ := host_cost_le q r hrr.le
  obtain ⟨j,k,hcontrol⟩ := control_poly F
  let z := max v k
  let B := j * 2^k + u
  refine ⟨H, A, p * B^p, z*p, hA, hf, fun i => ?_⟩
  let W := ⌊expBound a i.width⌋₊
  let R := min W (u * i.width^v)
  have hRun := F.runs N i (T := W) (R := R) (by
    intro hb hh m hm
    let x := F.request (F.encode i, m)
    have hv := F.request_valid i hb hh m hm
    have hw := F.request_width i hb hh m hm
    obtain ⟨T, run, hT, hR, hlen⟩ := hr x hv
    change (L.interval x).b = i.width at hw
    have hroom := hroom' x hv
    rw [hw] at hroom
    exact run.mono (Nat.le_floor (by simpa [P, IntervalLayout.family, expBound, hw] using hT))
      (le_min (Nat.le_floor (by simpa [P, IntervalLayout.family, expBound, hw] using hR)) hroom))
  obtain ⟨ho, hs⟩ := hh _ _ _ _ hRun
  constructor
  · have hb := width_pos i
    have hctl := (hcontrol i).2
    have he : j * (i.width + 1)^k ≤ j * 2^k * i.width^z := by
      calc
        _ ≤ j * (2 * i.width)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = j * 2^k * i.width^k := by rw [mul_pow, Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..))
    have hR : R ≤ u * i.width^z := (min_le_right ..).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
    have hS : (F.encode i).length + (6 * (F.encode i).length + 7 * i.width + R + 14) + 1 ≤
        B * i.width^z := by
      change _ ≤ (j * 2^k + u) * i.width^z
      rw [add_mul]
      have h := hctl.trans he
      omega
    intro cfg hcfg
    exact ((hs cfg hcfg).trans (Nat.mul_le_mul_left p (Nat.pow_le_pow_left hS p))).trans_eq (by
      rw [mul_pow, ← pow_mul, mul_assoc])
  · refine ⟨_, ho, fun hb => ?_⟩
    have hW : (W : ℝ) ≤ expBound a i.width := Nat.floor_le (exp_nonneg a _)
    have hR : (R : ℝ) ≤ expBound a i.width :=
      (show (R : ℝ) ≤ W by exact_mod_cast (min_le_left W (u * i.width ^ v))).trans hW
    obtain ⟨hL, hT, hS⟩ := hcost i W R hb hW hR
    exact hHost i.width (by exact_mod_cast hb) _ _ _ hL hT hS

end DLP.Algorithm
