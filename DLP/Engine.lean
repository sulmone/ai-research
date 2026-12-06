module

public import DLP.Engine.Schedule
public import DLP.Engine.Rate
public import CountedRecursion.Main
public import CountedRecursion.PolyQueries
public import PiecesCounted.Half
public import ExplicitCost.GroupingLemma
public import ExplicitCost.GroupingPoly
public import GivenStatement
public import Printed.HandOver
public import Printed.GroupingProcs
public import Printed.Close
public import QueryMachines.Runs
public import QueryMachines.Poly
public import CountKSat.Host
public import ToTuring.Lib.Int
public import ToTuring.Lib.Nat1
public import Mathlib.Tactic

@[expose] public section

namespace DLP.Engine

open Groundwork Groundwork.Prog Eight.SecNetworks Printed QueryMachines ExplicitCost
open Levels.Gen (K e)
open Turing

/-- Theorem B's half-pieces rate. -/
noncomputable def rho : ℝ := 1 / Real.sqrt 2

/-- The printed operation bound for the clique solver. -/
noncomputable def cliqueCost (x₀ C₀ l L B : ℕ) : ℝ :=
  CliqueLevels.bound (e rho x₀ l) (K x₀ l) C₀ L B

abbrev CliqueMachine := QueryMachine TableQuery ℤ ExplicitCost.Head ℤ

/-- Root grouping uses this interface for either piece evaluator. The room bound is independent
of the printed operation bound and of the queried tables. -/
structure CliqueSolver (M : CliqueMachine) (x₀ C₀ : ℕ) (room : ℕ → ℕ → ℕ → ℕ) : Prop where
  levelZero : 18 ≤ x₀
  poly : M.PolyTimeSteps
  runs : ∀ l L B : ℕ, 1 ≤ L → 1 ≤ B →
    SolvesCliques M (unary l, unary L, unary B) (K x₀ l) L B
      ⌊cliqueCost x₀ C₀ l L B⌋₊ (room l L B)

theorem exists_cliqueSolver : ∃ (x₀ C₀ : ℕ) (M : CliqueMachine),
    CliqueSolver M x₀ C₀ (fun l L B => ⌊cliqueCost x₀ C₀ l L B⌋₊) := by
  obtain ⟨c, D, Alg, h⟩ := PiecesCounted.halfPiecesExist
  obtain ⟨D', Alg', h', hshort⟩ := PiecesCounted.mayAssume rho c D Alg h
  let x₀ := max 18 (c + 2 + 5)
  have hx : 18 ≤ x₀ := le_max_left _ _
  have hx' : c + 2 + 5 ≤ 2 ^ x₀ :=
    (le_max_right _ _).trans (Nat.lt_two_pow_self (n := x₀)).le
  obtain ⟨C₀, hA⟩ := recursionSolves (c + 2)
  obtain ⟨hp, hr⟩ := hA rho x₀ D' Alg' h'
    ⟨h'.is, fun l => (hshort l).2.2.2, hx, hx'⟩
  refine ⟨x₀, C₀, cliqueMachine (c + 2) x₀ Alg', hx, hp, fun l L B hL hB W hW => ?_⟩
  obtain ⟨t, s, hrun, ht, hs⟩ := hr l L B W hL hB hW
  exact hrun.mono (Nat.le_floor ht) (Nat.le_floor hs)

/-- Label width and bit bound at the root grouping. -/
noncomputable def label (k g P U : ℕ) := AppRunningTime.Lof k g (((1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) P U

def bits (k g P B : ℕ) := AppRunningTime.B'of k g P B

private theorem label_pos {k g P U : ℕ} (hk : 0 < k) (hg : 0 < g) (hp : 0 < P) :
    1 ≤ label k g P U := by
  unfold label AppRunningTime.Lof
  apply Nat.ceil_pos.2
  have hk' : 0 < ((2 * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hk
  positivity

private theorem bits_pos {k g P B : ℕ} (hg : 0 < g) (hb : 0 < B) :
    1 ≤ bits k g P B :=
  Nat.le_trans (Nat.mul_pos (Nat.pow_pos hg) hb) (Nat.le_add_left _ _)

/-- Signed binary, with the sign first and the magnitude in least-significant-bit order. -/
def encode (z : ℤ) : List Bool := PolyT.sgn z :: Nat.bits z.natAbs

theorem encode_poly : PolyT encode := by
  unfold encode
  have hs := PolyT.sgn' (α := ℤ) PolyT.id'
  have ha := PolyT.bits (PolyT.natAbs (α := ℤ) PolyT.id')
  fun_prop

/-- Decode the signed binary result. Every engine output is in the canonical encoding. -/
def decode (w : List Bool) : ℤ := PolyT.mkZ (w.headD false) (PolyT.bval w.tail)

theorem decode_poly : PolyT decode :=
  PolyT.mkZ' (PolyT.headD PolyT.id' (PolyT.const false)) (PolyT.bval' (PolyT.tail PolyT.id'))

theorem decode_encode (z : ℤ) : decode (encode z) = z := by
  change PolyT.mkZ (PolyT.sgn z) (PolyT.bval (Nat.bits z.natAbs)) = z
  rw [PolyT.bval_bits]
  cases z with
  | ofNat q =>
    have h : ¬ ((q : ℤ) < 0) := not_lt_of_ge (by positivity)
    simp [PolyT.sgn, PolyT.mkZ, h]
  | negSucc q =>
    simp [PolyT.sgn, PolyT.mkZ]
    omega

/-- Prepare the unary grouping input from the procedures and the selected K. -/
def prepare {Q A C : Type} (Np : ProcsQ Q A C) (c : C) (k : ℕ) : GroupingInput :=
  ((1, 2 * k), ((unary k, unary (bins k)),
    inputOf (bins k) (Np.P c) (Np.B c) (Np.len c) (Np.cap c)))

private theorem prepare_poly {Q A C : Type} [Enc C] [Enc Q] [Enc A]
    (Np : ProcsQ Q A C) (hp : Given.PolyTimeProcs Np)
    {k : List Bool → ℕ} (hk : Unary k)
    {c : List Bool → C} (hc : PolyT c) : PolyT fun x => prepare Np (c x) (k x) := by
  have hg : Unary fun x => bins (k x) := by
    unfold bins
    exact (Unary.const 3).mul (PaddedDescent.F.unary_pow_const hk 8)
  have hP := hp.P.comp hc
  have hB := hp.B.comp hc
  have hl : Unary fun p : List Bool × ℕ => Np.len (c p.1) p.2 :=
    hp.len.comp (hc.comp PolyT.id'.fst |>.prodMk PolyT.id'.snd)
  have hcap : Unary fun p : List Bool × ℕ × ℕ => Np.cap (c p.1) p.2.1 p.2.2 :=
    hp.cap.comp (hc.comp PolyT.id'.fst |>.prodMk PolyT.id'.snd)
  have hi := inputOf_polyT_data (len := fun x => Np.len (c x))
    (cap := fun x => Np.cap (c x)) hg hP hB hl hcap
  have hk' := hk.poly
  unfold prepare
  change PolyT fun x => ((1, 2 * k x), ((unary (k x), unary (bins (k x))), _))
  fun_prop

/-- The step machine produced by the shared engine. At this layer the answer is a signed integer. -/
def machine {Q A C : Type} [HasSize C] (M : CliqueMachine) (x₀ : ℕ)
    (Np : ProcsQ Q A C) (O : Q → Option A) (mass : List Bool → ℕ)
    (context : List Bool × List Unit → C) : Stepped (List Bool) ℤ :=
  let args := fun x : List Bool =>
    let k := scheduledK x₀ (mass x)
    let c := context (x, unary (bins k))
    (c, prepare Np c k)
  Stepped.mapIn args
    ((groupingData M (levelArg x₀)).plug (answerOf (Np.close O)))

theorem machine_poly {Q A C : Type} [Enc Q] [Enc A] [HasSize C] [Enc C] [Carried C]
    {M : CliqueMachine} {x₀ C₀ : ℕ} {room : ℕ → ℕ → ℕ → ℕ}
    (hM : CliqueSolver M x₀ C₀ room)
    (Np : ProcsQ Q A C) (O : Q → Option A) (hp : Given.PolyTimeProcs Np) (ho : PolyT O)
    {mass : List Bool → ℕ} (hm : Unary mass) {context : List Bool × List Unit → C}
    (hc : PolyT context) : Nonempty (IsPolyT (machine M x₀ Np O mass context)) := by
  have hpM := groupingPoly.2 _ M _ hM.poly (levelArg_poly x₀)
  have hpA := answer_poly Np hp.mem hp.W hp.Ψ hp.f
  have hpClose := stPolyClose Q A _ _ Np.answer O hpA ho
  rw [answer_close] at hpClose
  obtain ⟨hpPlug⟩ := stPolyPlug _ _ _ _ _
    (groupingData M (levelArg x₀)) (answerOf (Np.close O)) hpM hpClose
  have hk := scheduledK_unary x₀ hm
  have hg : Unary fun x => bins (scheduledK x₀ (mass x)) := by
    unfold bins
    exact (Unary.const 3).mul (PaddedDescent.F.unary_pow_const hk 8)
  have hctx := hc.comp (PolyT.id'.prodMk hg)
  have hargs := hctx.prodMk (prepare_poly Np hp hk hctx)
  exact ⟨IsPolyT.mapIn hargs⟩

set_option maxHeartbeats 1500000 in
/-- The bounded step run uses precisely the room supplied by the clique solver,
plus the root search, entry computation and the closed network procedures. -/
theorem machine_runs {Q A C : Type} [Enc Q] [Enc A] [HasSize C] [Enc C]
    {M : CliqueMachine} {x₀ C₀ : ℕ} {room : ℕ → ℕ → ℕ → ℕ}
    (hM : CliqueSolver M x₀ C₀ room) :
    ∃ C₁ : ℕ, ∀ (Np : ProcsQ Q A C) (O : Q → Option A)
    (mass : List Bool → ℕ) (context : List Bool × List Unit → C) (x : List Bool),
    let l := level x₀ (mass x)
    let k := scheduledK x₀ (mass x)
    let g := bins k
    let c := context (x, unary g)
    ∀ (N : Net g) (P B τ S : ℕ), Given.IsGivenNetwork Np O c N P B τ S →
    let L := label k g P N.U
    let B' := bits k g P B
    ∃ T : ℕ,
      (machine M x₀ Np O mass context).Runs x T
        (size c + room l L B' + (g * (P + B) + size ((1 : ℕ), 2 * k)) ^ C₁ + S + 4) N.value ∧
      (T : ℝ) ≤ 3 * ((k : ℝ) ^ g +
        cliqueCost x₀ C₀ l L B' * (2 : ℝ) ^ (2 * (g : ℝ) * P / k) * τ) *
        ((g : ℝ) * (P + B)) ^ C₁ := by
  obtain ⟨C₁, hC₁⟩ := groupingExplicit
  refine ⟨C₁, ?_⟩
  intro Np O mass context x l k g c N P B τ S hN L B'
  have he : k = K x₀ l := (plan_spec hM.levelZero (mass x)).1
  have hk : 2 ≤ k := (plan_bounds hM.levelZero (mass x)).1
  have hg : 2 ≤ g := by
    unfold g bins
    have := Nat.pow_pos (by omega : 0 < k) (n := 8)
    omega
  have hL : 1 ≤ L := label_pos (by omega) (by omega) hN.1.is.P_pos
  have hB' : 1 ≤ B' := bits_pos (by omega) hN.1.is.B_pos
  have hcase : AppRunningTime.Cases k g (((1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) P N.c := by
    left
    push_cast
    exact ⟨rfl, rfl⟩
  have hc : SolvesCliques M (levelArg x₀ (unary k, unary L, unary B')) k L B'
      ⌊cliqueCost x₀ C₀ l L B'⌋₊ (room l L B') := by
    rw [he, levelArg_eq hM.levelZero]
    exact hM.runs l L B' hL hB'
  obtain ⟨t, ⟨own, queries, hrun, hcount⟩, htime⟩ :=
    hC₁ _ M (levelArg x₀) 1 (2 * k) k g N P B τ
      ⌊cliqueCost x₀ C₀ l L B'⌋₊ (room l L B') hk hg (by decide) (by omega)
      hN.1.is hN.1.τ_pos hcase hc
  have hr := stPlug _ _ _ _ _ (groupingData M (levelArg x₀)) (answerOf (Np.close O))
    (netOracle N) c (groupingInput 1 (2 * k) k N P B) own _ (S + 3) queries N.value
    (fun _ => τ) hrun (fun _ _ _ hv => answerOf_runs hN.1.given hv)
  have hargs : prepare Np c k = groupingInput 1 (2 * k) k N P B := by
    unfold prepare groupingInput dataInput
    rw [← Printed.inputOf_eq N P B _ _ hN.1.given.len_eq hN.1.given.cap_eq]
    have hP : Np.P c = P := hN.1.given.P_eq
    have hB : Np.B c = B := hN.1.given.B_eq
    rw [hP, hB]
    rfl
  simp only [QueryMachine.sum_map_const] at hr hcount
  refine ⟨own + queries.length * (τ + 2), ?_, ?_⟩
  · apply Stepped.mapIn_runs
    change ((groupingData M (levelArg x₀)).plug (answerOf (Np.close O))).Runs (c, prepare Np c k) _ _ _
    rw [hargs]
    exact hr.mono le_rfl (by omega)
  · have hle : own + queries.length * (τ + 2) ≤ 3 * t := by
      have := Nat.le_mul_of_pos_right queries.length hN.1.τ_pos
      rw [Nat.mul_add]
      omega
    have hle' : ((own + queries.length * (τ + 2) : ℕ) : ℝ) ≤ 3 * (t : ℝ) := by
      exact_mod_cast hle
    have hcast : (↑⌊cliqueCost x₀ C₀ l L B'⌋₊ : ℝ) ≤ cliqueCost x₀ C₀ l L B' := by
      apply Nat.floor_le
      unfold cliqueCost CliqueLevels.bound
      positivity
    calc
      _ ≤ 3 * (t : ℝ) := hle'
      _ ≤ 3 * (((k : ℝ) ^ g + cliqueCost x₀ C₀ l L B' *
        (2 : ℝ) ^ (2 * (g : ℝ) * P / k) * τ) * ((g : ℝ) * (P + B)) ^ C₁) := by
        gcongr
        exact htime.trans (by gcongr)
      _ = _ := by ring

private theorem label_bound {k g P U : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 2 * label k g P U ≤ U + (g : ℝ) * P + (k : ℝ) ^ 2 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hformula : 2 * (((1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) * (g : ℝ) * P = (g : ℝ) * P / k := by
    push_cast
    field_simp
  unfold label AppRunningTime.Lof
  rw [hformula]
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ ((U : ℝ) + (g : ℝ) * P / k) / (k : ℝ) ^ 2 by positivity)
  have hceil' := mul_le_mul_of_nonneg_left hceil.le (show 0 ≤ (k : ℝ) ^ 2 by positivity)
  have hdiv : (g : ℝ) * P / k ≤ (g : ℝ) * P :=
    div_le_self (by positivity) (by linarith)
  rw [mul_add, mul_div_cancel₀ _ (by positivity : (k : ℝ) ^ 2 ≠ 0), mul_one] at hceil'
  linarith

private theorem half_rate {x₀ l : ℕ} (hx : 18 ≤ x₀) {n : ℝ}
    (hn : 2 ≤ n) (hN : n ≤ (K x₀ l : ℝ) ^ 400) :
    0 ≤ e rho x₀ l ∧ e rho x₀ l * Real.sqrt (Real.logb 2 n) ≤
      Real.sqrt (400 * (3 * (x₀ : ℝ) + 6)) := by
  have hroot : Real.sqrt 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hρpos : 0 < rho := by unfold rho; positivity
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hρ : 1 / 2 ≤ rho := (le_div_iff₀ (by positivity)).2 (by
    nlinarith [Real.sqrt_nonneg (2 : ℝ)])
  have hρ' : rho < 1 := (div_lt_iff₀ (by positivity)).2 (by
    nlinarith [Real.sqrt_nonneg (2 : ℝ)])
  have hα : Real.logb 2 (1 / rho) = 1 / 2 := by
    rw [rho, one_div_one_div, hroot, Real.logb_rpow (by norm_num) (by norm_num)]
  have hl := ExplicitCost.partAPrinted.rho_pow rho x₀ l hρ hρ' hx
  rw [hα, ← Real.sqrt_eq_rpow] at hl
  have he := ExplicitCost.partAPrinted.e_le rho x₀ l hρ hρ' hx
  have hek : e rho x₀ l ≤ Real.sqrt ((3 * (x₀ : ℝ) + 6) / Real.logb 2 (K x₀ l)) :=
    he.trans ((mul_le_of_le_one_left (by positivity : 0 ≤ rho ^ l) (by norm_num : (0.85 : ℝ) ≤ 1)).trans hl)
  have hk : (2 : ℝ) ≤ K x₀ l := by exact_mod_cast level_two hx l
  have hlg : 0 < Real.logb 2 (K x₀ l) := by have := log_one_le hk; linarith
  have hnlog := log_polynomial hk (by linarith : 0 < n) hN
  have hratio : (3 * (x₀ : ℝ) + 6) / Real.logb 2 (K x₀ l) * Real.logb 2 n ≤
      400 * (3 * (x₀ : ℝ) + 6) := by
    calc
      _ ≤ (3 * (x₀ : ℝ) + 6) / Real.logb 2 (K x₀ l) *
          (400 * Real.logb 2 (K x₀ l)) := by gcongr; exact_mod_cast hnlog
      _ = _ := by field_simp
  exact ⟨(by positivity : 0 ≤ rho ^ l / 2).trans
      (ExplicitCost.partAPrinted.e_ge rho x₀ l hρ hρ' hx),
    calc
      _ ≤ Real.sqrt ((3 * (x₀ : ℝ) + 6) / Real.logb 2 (K x₀ l)) *
          Real.sqrt (Real.logb 2 n) := by gcongr
      _ ≤ _ := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ (3 * (x₀ : ℝ) + 6) /
          Real.logb 2 (K x₀ l))]
        exact Real.sqrt_le_sqrt hratio⟩

/-- The M7 greedy capacity gives the linear part of the root budget when Δ ≤ n^(3/4).
Here n may already include the small-input padding. -/
theorem greedy_root_load {n k g U P mass Δ : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hK : k ^ 40 ≤ n) (hg : g = bins k) (hU : U ≤ n) (hm : mass ≤ n)
    (hΔ : Δ ^ 4 ≤ n ^ 3) (hP : P ≤ max 1 (mass / g + Δ)) :
    U + g * P ≤ 8 * n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hK' : (k : ℝ) ^ 8 ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have hh := power_bound (k := (k : ℝ)) (b := (n : ℝ)) (i := 8) (j := 40)
      (by positivity) (by positivity) (by decide) (by exact_mod_cast hK)
    exact hh.trans (le_of_eq (congrArg (fun e : ℝ => (n : ℝ) ^ e) (by norm_num)))
  have hg' : (g : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 5 : ℝ) := by
    rw [hg, bins]
    push_cast
    gcongr
  have hΔ' : (Δ : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
    have hh := power_bound (k := (Δ : ℝ)) (b := (n : ℝ) ^ 3) (i := 1) (j := 4)
      (by positivity) (by positivity) (by decide) (by exact_mod_cast hΔ)
    rw [pow_one, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ))] at hh
    norm_num at hh ⊢
    exact hh
  have hsub (e : ℝ) (he : e ≤ 1) : (n : ℝ) ^ e ≤ n := by
    calc
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) he
      _ = _ := Real.rpow_one _
  have hgn : (g : ℝ) ≤ 3 * (n : ℝ) :=
    hg'.trans (mul_le_mul_of_nonneg_left (hsub (1 / 5) (by norm_num)) (by norm_num))
  have hgΔ : (g : ℝ) * Δ ≤ 3 * (n : ℝ) := by
    calc
      _ ≤ (3 * (n : ℝ) ^ (1 / 5 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) := by gcongr
      _ = 3 * (n : ℝ) ^ (19 / 20 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < (n : ℝ))]
        congr 2
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsub (19 / 20) (by norm_num)) (by norm_num)
  have h₁ : g ≤ 3 * n := by exact_mod_cast hgn
  have h₂ : g * Δ ≤ 3 * n := by exact_mod_cast hgΔ
  have h₃ : g * (mass / g) ≤ mass := Nat.mul_div_le mass g
  have h₄ : g * P ≤ g * (1 + (mass / g + Δ)) :=
    Nat.mul_le_mul_left _ (hP.trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)))
  simp only [Nat.mul_add, Nat.mul_one] at h₄
  omega

/-- Bounds needed from the network family. The linear estimate is on the total and the
bin capacity, while the remaining input and procedure sizes may be polynomial. -/
structure RootBudget (n g U P B τ contextSize S inputLength A d : ℕ) : Prop where
  linear : U + g * P ≤ A * n
  polynomial : B + τ + contextSize + S + inputLength ≤ n ^ d

private theorem root_polynomial {n k g U P B τ ctx S len A d : ℕ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) (hg : g = bins k) (hkp : k ^ 40 ≤ n)
    (_hp : 1 ≤ P) (budget : RootBudget n g U P B τ ctx S len A d) :
    let p := d + A + 4
    let L := label k g P U
    let B' := bits k g P B
    (k : ℝ) ^ 2 * L ≤ (A + 1) * n ∧
    (k : ℝ) * (L + B') ≤ (n : ℝ) ^ (6 * p) ∧
    g * (P + B) + size ((1 : ℕ), 2 * k) ≤ n ^ (3 * p) ∧
    τ ≤ n ^ p ∧ ctx + S + 4 ≤ n ^ (3 * p) ∧ len ≤ n ^ p := by
  intro p L B'
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpow (i : ℕ) (hi : i ≤ 40) : k ^ i ≤ n :=
    (Nat.pow_le_pow_right (by omega : 0 < k) hi).trans hkp
  have hkn : k ≤ n := by simpa using hpow 1 (by decide)
  have hg' : 1 ≤ g := by change 0 < g; rw [hg]; unfold bins; positivity
  have hgn : g ≤ 3 * n := by rw [hg, bins]; exact Nat.mul_le_mul_left _ (hpow 8 (by decide))
  have hvn : n ^ 4 ≤ n ^ p := Nat.pow_le_pow_right (by omega) (by omega)
  have hvd : n ^ d ≤ n ^ p := Nat.pow_le_pow_right (by omega) (by omega)
  have hAn : A * n ≤ n ^ p := by
    have hh : A ≤ n ^ A := (Nat.lt_two_pow_self (n := A)).le.trans
      (Nat.pow_le_pow_left hn A)
    calc
      _ ≤ n ^ A * n := Nat.mul_le_mul_right _ hh
      _ = n ^ (A + 1) := (pow_succ n A).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  let v := n ^ p
  have hv : 4 ≤ v := (by
    calc 4 ≤ n ^ 4 := (show 4 ≤ (2 : ℕ) ^ 4 by decide).trans (Nat.pow_le_pow_left hn 4)
         _ ≤ _ := hvn)
  have hnv : n ≤ v := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans hvn
  have hgv : g ≤ v := by
    have hh : 3 * n ≤ n ^ 4 := by
      calc
        _ ≤ n ^ 3 * n := Nat.mul_le_mul_right _ ((show 3 ≤ (2 : ℕ) ^ 3 by decide).trans (Nat.pow_le_pow_left hn 3))
        _ = _ := (pow_succ n 3).symm
    exact hgn.trans (hh.trans hvn)
  have hgvP : g * P ≤ v := (Nat.le_add_left _ _).trans (budget.linear.trans hAn)
  have hpv : P ≤ v := (Nat.le_mul_of_pos_left _ hg').trans hgvP
  have hBv : B ≤ v := by have := budget.polynomial.trans hvd; omega
  have hkv := hkn.trans hnv
  have hζ : size ((1 : ℕ), 2 * k) ≤ v := by
    have hz := Groundwork.Prog.size_nat_le (2 * k)
    have hsize : size ((1 : ℕ), 2 * k) = 2 + size (2 * k) := by
      rw [size_prod]
      exact congrArg (· + size (2 * k)) (show size (1 : ℕ) = 2 by decide)
    have h4 : 2 * n + 3 ≤ n ^ 4 := by
      have hh : 8 ≤ n ^ 3 := (show 8 ≤ (2 : ℕ) ^ 3 by decide).trans (Nat.pow_le_pow_left hn 3)
      rw [pow_succ]
      have := Nat.mul_le_mul_right n hh
      omega
    omega
  have hlin : (U : ℝ) + g * P ≤ (A : ℝ) * n := by exact_mod_cast budget.linear
  have hk2n : (k : ℝ) ^ 2 ≤ n := by exact_mod_cast hpow 2 (by decide)
  have hL := label_bound (g := g) (P := P) (U := U) hk
  have hLlin : (k : ℝ) ^ 2 * L ≤ (A + 1) * n := by linarith
  have hLvm : (k : ℝ) ^ 2 * L ≤ 2 * (v : ℝ) := by
    have h : (A : ℝ) * n ≤ v := by exact_mod_cast hAn
    have hnv' : (n : ℝ) ≤ v := by exact_mod_cast hnv
    nlinarith
  have hLv : (L : ℝ) ≤ 2 * v := (le_mul_of_one_le_left (by positivity)
    (by nlinarith : 1 ≤ (k : ℝ) ^ 2)).trans hLvm
  have hB' : B' ≤ 3 * v + v ^ 3 := by
    unfold B' bits AppRunningTime.B'of
    have hl : (2 * g * P + k - 1) / k ≤ 3 * v := by
      have hnle := Nat.div_le_self (2 * g * P + k - 1) k
      have htwice : 2 * g * P = 2 * (g * P) := Nat.mul_assoc .. 
      omega
    refine Nat.add_le_add hl ?_
    calc
      _ ≤ v ^ 2 * v := Nat.mul_le_mul (Nat.pow_le_pow_left hgv 2) hBv
      _ = _ := (pow_succ v 2).symm
  have hKLB : (k : ℝ) * (L + B') ≤ (v : ℝ) ^ 6 := by
    have hv' : (4 : ℝ) ≤ v := by exact_mod_cast hv
    have hB'v : (B' : ℝ) ≤ 3 * (v : ℝ) + (v : ℝ) ^ 3 := by exact_mod_cast hB'
    calc
      _ ≤ (v : ℝ) * (2 * (v : ℝ) + (3 * (v : ℝ) + (v : ℝ) ^ 3)) := by gcongr
      _ = 5 * (v : ℝ) ^ 2 + (v : ℝ) ^ 4 := by ring
      _ ≤ 2 * (v : ℝ) ^ 4 := by nlinarith [mul_nonneg (show 0 ≤ (v : ℝ) ^ 2 - 5 by nlinarith) (sq_nonneg (v : ℝ))]
      _ ≤ (v : ℝ) ^ 6 := by nlinarith [mul_nonneg (show 0 ≤ (v : ℝ) ^ 2 - 2 by nlinarith) (show 0 ≤ (v : ℝ) ^ 4 by positivity)]
  have hbase : g * (P + B) + size ((1 : ℕ), 2 * k) ≤ v ^ 3 := by
    calc
      _ ≤ v * (v + v) + v := by gcongr
      _ = 2 * v ^ 2 + v := by ring
      _ ≤ 3 * v ^ 2 := by nlinarith
      _ ≤ v ^ 3 := by
        rw [show v ^ 3 = v ^ 2 * v by ring, Nat.mul_comm 3 (v ^ 2)]
        exact Nat.mul_le_mul_left _ (by omega)
  have hsize : ctx + S + 4 ≤ v ^ 3 := by
    have hsum : ctx + S ≤ v := by have := budget.polynomial.trans hvd; omega
    have hh : 2 * v ≤ v ^ 3 := by
      rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, Nat.mul_comm 2 v]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    omega
  have hp3 : v ^ 3 = n ^ (3 * p) := by rw [Nat.mul_comm, pow_mul]
  refine ⟨hLlin, ?_, hp3 ▸ hbase, ?_, hp3 ▸ hsize, ?_⟩
  · rw [Nat.mul_comm 6 p, pow_mul]
    exact_mod_cast hKLB
  · have := budget.polynomial.trans hvd
    omega
  · have := budget.polynomial.trans hvd
    omega

set_option maxHeartbeats 2000000 in
private theorem root_time_bound (x₀ C₀ C₁ A d : ℕ) (hx : 18 ≤ x₀) :
    ∃ a : ℝ, 0 < a ∧ ∀ (n l k g U P B τ ctx S len : ℕ),
      2 ≤ n → k = K x₀ l → k ^ 40 ≤ n → n ≤ k ^ 400 → g = bins k →
      1 ≤ P → 1 ≤ B → RootBudget n g U P B τ ctx S len A d →
      let L := label k g P U
      let B' := bits k g P B
      let w := (2 : ℝ) ^ (a * rate n)
      3 * ((k : ℝ) ^ g + cliqueCost x₀ C₀ l L B' * (2 : ℝ) ^ (2 * (g : ℝ) * P / k) * τ) *
          ((g : ℝ) * (P + B)) ^ C₁ ≤ w ∧
      cliqueCost x₀ C₀ l L B' ≤ w ∧
      (ctx + S + 4 + (g * (P + B) + size ((1 : ℕ), 2 * k)) ^ C₁ : ℕ) ≤ w ∧
      (len : ℝ) ≤ w := by
  obtain ⟨a, ha, haRate⟩ := log_cost_le
  let p := d + A + 4
  let E := Real.sqrt (400 * (3 * (x₀ : ℝ) + 6))
  let u := ((A : ℝ) + 1) * E + (C₀ : ℝ) * (6 * p) * a
  let v := 3 * a + u + (2 * A + p) * a
  let w := v + (3 * p * (C₁ + 1) + 4) * a + (p + 2) * a
  have hu : 0 ≤ u := by unfold u E; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  refine ⟨w, by unfold w; positivity, ?_⟩
  intro n l k g U P B τ ctx S len hn he hkn hnk hg hp hb hbudget L B' W
  have hk : 2 ≤ k := he ▸ level_two hx l
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hg' : (0 : ℝ) ≤ g := by positivity
  have hb' : 0 < B' := bits_pos (by
    rw [hg]; unfold bins; positivity) hb
  have Lpos : 0 < L := label_pos (by omega) (by rw [hg]; unfold bins; positivity) hp
  have hR := rate_pos hn'
  let H := (n : ℝ) ^ (399 / 400 : ℝ)
  have hH : 1 ≤ H := Real.one_le_rpow (by linarith) (by norm_num)
  have hln := log_one_le hn'
  have haH : H * Real.logb 2 n ≤ a * rate n := haRate n hn'
  have hlog : Real.logb 2 n ≤ a * rate n :=
    (le_mul_of_one_le_left (by linarith) hH).trans haH
  have haR : 1 ≤ a * rate n := hln.trans hlog
  have hH' : H ≤ a * rate n := (le_mul_of_one_le_right (by linarith) hln).trans haH
  have hpow (i : ℕ) (hi : (i : ℝ) / 40 ≤ 399 / 400) : (k : ℝ) ^ i ≤ H :=
    (power_bound (by positivity) (by positivity) (j := 40) (by decide) (by exact_mod_cast hkn)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hi)
  have hkl : Real.logb 2 k ≤ Real.logb 2 n := by
    have hkN : k ≤ n := (Nat.le_self_pow (by decide : 40 ≠ 0) k).trans hkn
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by exact_mod_cast hkN)
  have hG : (g : ℝ) ≤ 3 * H := by
    rw [hg, bins]
    push_cast
    gcongr
    exact hpow 8 (by norm_num)
  have hKlog : (g : ℝ) * Real.logb 2 k ≤ (3 * a) * rate n := by
    calc
      _ ≤ (3 * H) * Real.logb 2 n := by
        have := log_one_le hk'
        gcongr
      _ = 3 * (H * Real.logb 2 n) := by ring
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have hkPow : (k : ℝ) ^ g ≤ (2 : ℝ) ^ (3 * a * rate n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num)
      (by linarith : 0 < (k : ℝ)), ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  obtain ⟨hL, hBase, hWork, hτ, hSz, hLen⟩ := root_polynomial hn hk hg hkn hp hbudget
  have hXpos : 0 < (k : ℝ) * ((L : ℝ) + B') := by
    have hLr : (0 : ℝ) < L := by exact_mod_cast Lpos
    positivity
  have hXlog := log_polynomial hn' hXpos hBase
  have hFactor : (C₀ : ℝ) * (k : ℝ) ^ 2 * Real.logb 2 ((k : ℝ) * ((L : ℝ) + B')) ≤
      ((C₀ : ℝ) * (6 * p) * a) * rate n := by
    have hX1 : (1 : ℝ) ≤ (k : ℝ) * ((L : ℝ) + B') := by
      have hLr : (1 : ℝ) ≤ L := by exact_mod_cast Lpos
      nlinarith
    have hX0 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hX1
    calc
      _ ≤ (C₀ : ℝ) * H * ((6 * (p : ℝ)) * Real.logb 2 n) := by
        gcongr
        · exact hpow 2 (by norm_num)
        · exact_mod_cast hXlog
      _ = (C₀ : ℝ) * (6 * p) * (H * Real.logb 2 n) := by ring
      _ ≤ _ := by rw [mul_assoc ((C₀ : ℝ) * (6 * p))]; gcongr
  have hE := half_rate (l := l) hx hn' (by rw [← he]; exact_mod_cast hnk)
  have hExp : e rho x₀ l * (k : ℝ) ^ 2 * L ≤ ((A : ℝ) + 1) * E * rate n := by
    unfold rate
    rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.2 (by linarith))]
    calc
      _ = (e rho x₀ l * Real.sqrt (Real.logb 2 n)) * ((k : ℝ) ^ 2 * L) := by ring
      _ ≤ E * (((A : ℝ) + 1) * n) := by gcongr; exact hE.2
      _ = _ := by ring
  have hClique : cliqueCost x₀ C₀ l L B' ≤ (2 : ℝ) ^ (u * rate n) := by
    unfold cliqueCost CliqueLevels.bound
    rw [← he]
    have heq : ((k : ℝ) * ((L : ℝ) + B')) ^ (C₀ * k ^ 2) =
        (2 : ℝ) ^ ((C₀ : ℝ) * (k : ℝ) ^ 2 * Real.logb 2 ((k : ℝ) * ((L : ℝ) + B'))) := by
      have hX := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hXpos
      conv_lhs =>
        rw [← hX, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [heq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold u
    nlinarith
  have hQueries : 2 * (g : ℝ) * P / k ≤ (2 * A * a) * rate n := by
    have hLin : (g : ℝ) * P ≤ (A : ℝ) * n := by
      exact_mod_cast (Nat.le_add_left (g * P) U).trans hbudget.linear
    calc
      _ = 2 * ((g : ℝ) * P) / k := by ring
      _ ≤ 2 * ((A : ℝ) * n) / k := by gcongr
      _ = (2 * (A : ℝ)) * (n / (k : ℝ)) := by ring
      _ ≤ (2 * (A : ℝ)) * (a * rate n) :=
        mul_le_mul_of_nonneg_left
          ((inv_power_bound (k := (k : ℝ)) (by linarith) (by linarith) (by exact_mod_cast hnk)).trans hH')
          (by positivity)
      _ = _ := by ring
  have hPolyExp (j : ℕ) : (n : ℝ) ^ j ≤ (2 : ℝ) ^ ((j : ℝ) * a * rate n) := by
    conv_lhs =>
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by linarith : (0 : ℝ) < n),
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) j)]
  have hτ' : (τ : ℝ) ≤ (2 : ℝ) ^ ((p : ℝ) * a * rate n) :=
    (by exact_mod_cast hτ : (τ : ℝ) ≤ (n : ℝ) ^ p).trans (hPolyExp p)
  have hProd : cliqueCost x₀ C₀ l L B' * (2 : ℝ) ^ (2 * (g : ℝ) * P / k) * τ ≤
      (2 : ℝ) ^ (v * rate n) := by
    calc
      _ ≤ (2 : ℝ) ^ (u * rate n) * (2 : ℝ) ^ ((2 * A * a) * rate n) *
          (2 : ℝ) ^ ((p : ℝ) * a * rate n) := by
        have hq := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hQueries
        exact mul_le_mul (mul_le_mul hClique hq (by positivity) (by positivity)) hτ'
          (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h : 0 ≤ 3 * a * rate n := by positivity
        unfold v
        linarith
  have hSearch : (k : ℝ) ^ g ≤ (2 : ℝ) ^ (v * rate n) := hkPow.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right
      (by unfold v; nlinarith [show 0 ≤ (2 * (A : ℝ) + p) * a by positivity]) hR.le))
  have hWorkPow : ((g * (P + B) + size ((1 : ℕ), 2 * k)) ^ C₁ : ℕ) ≤ n ^ (3 * p * C₁) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hWork _
  have hWork' : (((g * (P + B) + size ((1 : ℕ), 2 * k)) ^ C₁ : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((3 * (p : ℝ) * C₁) * a * rate n) := by
    have hh := (by exact_mod_cast hWorkPow :
      (((g * (P + B) + size ((1 : ℕ), 2 * k)) ^ C₁ : ℕ) : ℝ) ≤
        (n : ℝ) ^ (3 * p * C₁)).trans (hPolyExp (3 * p * C₁))
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh
  have ht : 3 * ((k : ℝ) ^ g + cliqueCost x₀ C₀ l L B' * (2 : ℝ) ^ (2 * (g : ℝ) * P / k) * τ) *
      ((g : ℝ) * (P + B)) ^ C₁ ≤ W := by
    have hF : ((g : ℝ) * (P + B)) ^ C₁ ≤
        (2 : ℝ) ^ ((3 * (p : ℝ) * C₁) * a * rate n) := by
      apply le_trans _ hWork'
      push_cast
      exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _
    calc
      _ ≤ 3 * ((2 : ℝ) ^ (v * rate n) + (2 : ℝ) ^ (v * rate n)) *
          (2 : ℝ) ^ ((3 * (p : ℝ) * C₁) * a * rate n) := by gcongr
      _ ≤ (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (v * rate n) *
          (2 : ℝ) ^ ((3 * (p : ℝ) * C₁) * a * rate n) := by
        rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
        have h :
            0 ≤ (2 : ℝ) ^ (v * rate n) * (2 : ℝ) ^ ((3 * (p : ℝ) * C₁) * a * rate n) :=
          by positivity
        calc
          _ = 6 * ((2 : ℝ) ^ (v * rate n) * (2 : ℝ) ^ ((3 * (p : ℝ) * C₁) * a * rate n)) := by ring
          _ ≤ 8 * ((2 : ℝ) ^ (v * rate n) * (2 : ℝ) ^ ((3 * (p : ℝ) * C₁) * a * rate n)) := by linarith
          _ = _ := by ring
      _ ≤ _ := by
        dsimp [W]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hplus : 0 ≤ (p + 2 : ℝ) * a * rate n := by positivity
        have hnon : 0 ≤ 3 * (p : ℝ) * a * rate n := by positivity
        unfold w
        linarith
  have hs' : ((ctx + S + 4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((3 * (p : ℝ)) * a * rate n) := by
    have hh := (by exact_mod_cast hSz : ((ctx + S + 4 : ℕ) : ℝ) ≤
        (n : ℝ) ^ (3 * p)).trans (hPolyExp (3 * p))
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh
  have hCw : u ≤ w := by
    unfold w v
    nlinarith [show 0 ≤ (2 * (A : ℝ) + p) * a by positivity,
      show 0 ≤ (3 * (p : ℝ) * (C₁ + 1) + 4) * a by positivity, show 0 ≤ (p + 2 : ℝ) * a by positivity]
  have hlen' : (len : ℝ) ≤ (2 : ℝ) ^ ((p : ℝ) * a * rate n) :=
    (by exact_mod_cast hLen : (len : ℝ) ≤ (n : ℝ) ^ p).trans (hPolyExp p)
  let roomExp := 3 * (p : ℝ) * (C₁ + 1) * a
  have hsExp : (2 : ℝ) ^ ((3 * (p : ℝ)) * a * rate n) ≤ (2 : ℝ) ^ (roomExp * rate n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hx : 0 ≤ 3 * (p : ℝ) * C₁ * a * rate n := by positivity
    unfold roomExp
    linarith
  have hwExp : (2 : ℝ) ^ ((3 * (p : ℝ) * C₁) * a * rate n) ≤ (2 : ℝ) ^ (roomExp * rate n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hx : 0 ≤ 3 * (p : ℝ) * a * rate n := by positivity
    unfold roomExp
    linarith
  refine ⟨ht, hClique.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)), ?_,
    hlen'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      apply mul_le_mul_of_nonneg_right _ hR.le
      unfold w
      nlinarith [show 0 ≤ (3 * (p : ℝ) * (C₁ + 1) + 4) * a by positivity]))⟩
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ (roomExp * rate n) + (2 : ℝ) ^ (roomExp * rate n) := by
      refine add_le_add ?_ ?_
      · push_cast at hs'
        exact hs'.trans hsExp
      · push_cast at hWork'
        exact hWork'.trans hwExp
    _ = (2 : ℝ) ^ (1 + roomExp * rate n) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      ring
    _ ≤ W := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp [W, w, v, roomExp]
      have hz : 0 ≤ u * rate n := mul_nonneg hu hR.le
      have ht : 0 ≤ (2 * (A : ℝ)) * a * rate n := by positivity
      have hp' : 0 ≤ (p : ℝ) * a * rate n := by positivity
      linarith

/-- A binary input family with a bin constructor for any supplied number of bins. -/
structure NetworkFamily (Q A C : Type) where
  procs : ProcsQ Q A C
  oracle : Q → Option A
  mass : List Bool → ℕ
  bitSize : List Bool → ℕ
  valid : List Bool → Prop
  context : List Bool × List Unit → C
  network : List Bool → (g : ℕ) → Net g
  steps : List Bool → ℕ → ℕ
  stateSize : List Bool → ℕ → ℕ
  value : List Bool → ℤ

namespace NetworkFamily

variable {Q A C : Type}

def k (F : NetworkFamily Q A C) (x₀ : ℕ) (x : List Bool) : ℕ :=
  scheduledK x₀ (F.mass x)

def g (F : NetworkFamily Q A C) (x₀ : ℕ) (x : List Bool) : ℕ :=
  bins (F.k x₀ x)

def ctx (F : NetworkFamily Q A C) (x₀ : ℕ) (x : List Bool) : C :=
  F.context (x, unary (F.g x₀ x))

noncomputable def rootLabel (F : NetworkFamily Q A C) (x₀ : ℕ) (x : List Bool) : ℕ :=
  label (F.k x₀ x) (F.g x₀ x) (F.procs.P (F.ctx x₀ x)) (F.network x (F.g x₀ x)).U

def rootBits (F : NetworkFamily Q A C) (x₀ : ℕ) (x : List Bool) : ℕ :=
  bits (F.k x₀ x) (F.g x₀ x) (F.procs.P (F.ctx x₀ x)) (F.procs.B (F.ctx x₀ x))

/-- The input and the network procedures have uniform certificates for this family. -/
structure Certified [Enc Q] [Enc A] [HasSize C] [Enc C]
    (F : NetworkFamily Q A C) (x₀ : ℕ) : Prop where
  mass : Unary F.mass
  context : PolyT F.context
  oracle : PolyT F.oracle
  procs : Given.PolyTimeProcs F.procs
  given : ∀ x, F.valid x →
    Given.IsGivenNetwork F.procs F.oracle (F.ctx x₀ x) (F.network x (F.g x₀ x))
      (F.procs.P (F.ctx x₀ x)) (F.procs.B (F.ctx x₀ x)) (F.steps x (F.g x₀ x))
      (F.stateSize x (F.g x₀ x))
  value : ∀ x, F.valid x → (F.network x (F.g x₀ x)).value = F.value x
  size : ∃ A : ℕ, ∀ x, F.valid x → 2 ≤ F.bitSize x ∧ F.mass x ≤ A * F.bitSize x
  cost : ∃ A d : ℕ, ∀ x, F.valid x →
    RootBudget (paddedMass x₀ (F.mass x)) (F.g x₀ x) (F.network x (F.g x₀ x)).U
      (F.procs.P (F.ctx x₀ x)) (F.procs.B (F.ctx x₀ x)) (F.steps x (F.g x₀ x))
      (Groundwork.size (F.ctx x₀ x)) (F.stateSize x (F.g x₀ x)) x.length A d

end NetworkFamily

/-- The observable statement used by the outer DLP algorithm. -/
def CountsWithin {Q A C : Type} (F : NetworkFamily Q A C)
    (N : TM2ComputableAux Bool Bool) (a : ℝ) : Prop :=
  ∀ x, F.valid x → ∃ t : ℕ, (t : ℝ) ≤ (2 : ℝ) ^ (a * rate (F.bitSize x)) ∧
    Nonempty (TM2OutputsInTime N.tm (x.map N.inputAlphabet.invFun)
      (some ((encode (F.value x)).map N.outputAlphabet.invFun)) t)

/-- Room in the integer-valued engine, including the root grouping and the network procedures. -/
noncomputable def runRoom {Q A C : Type} [HasSize C] (F : NetworkFamily Q A C) (x₀ C₁ : ℕ)
    (room : ℕ → ℕ → ℕ → ℕ) (x : List Bool) : ℕ :=
  let k := F.k x₀ x
  let g := F.g x₀ x
  let ctx := F.ctx x₀ x
  let P := F.procs.P ctx
  let B := F.procs.B ctx
  Groundwork.size ctx + room (level x₀ (F.mass x)) (F.rootLabel x₀ x) (F.rootBits x₀ x) +
    (g * (P + B) + Groundwork.size ((1 : ℕ), 2 * k)) ^ C₁ + F.stateSize x g + 4

/-- A uniform run and explicit time and room bounds before TM2 simulation. -/
theorem family_runs_with_rates {Q A C : Type} [Enc Q] [Enc A] [HasSize C] [Enc C]
    {M : CliqueMachine} {x₀ C₀ : ℕ} {room : ℕ → ℕ → ℕ → ℕ}
    (hM : CliqueSolver M x₀ C₀ room)
    (F : NetworkFamily Q A C) (hF : F.Certified x₀)
    (hroom : ∃ a : ℝ, 0 ≤ a ∧ ∀ x, F.valid x →
      (room (level x₀ (F.mass x)) (F.rootLabel x₀ x) (F.rootBits x₀ x) : ℝ) ≤
        (2 : ℝ) ^ (a * rate (paddedMass x₀ (F.mass x)))) :
    ∃ (C₁ : ℕ) (a : ℝ), 0 < a ∧ ∀ x, F.valid x → ∃ T : ℕ,
      let R := runRoom F x₀ C₁ room x
      let w := (2 : ℝ) ^ (a * rate (F.bitSize x))
      (machine M x₀ F.procs F.oracle F.mass F.context).Runs x T R (F.value x) ∧
        (T : ℝ) ≤ w ∧ (R : ℝ) ≤ w ∧ (x.length : ℝ) ≤ w := by
  obtain ⟨C₁, hruns⟩ := machine_runs (Q := Q) (A := A) (C := C) hM
  obtain ⟨A, d, hbudget⟩ := hF.cost
  obtain ⟨a, ha, hbound⟩ := root_time_bound x₀ C₀ C₁ A d hM.levelZero
  obtain ⟨s, hs, hroom⟩ := hroom
  obtain ⟨c, hc, hscale⟩ := log_cost_le
  let a' := a + s + c
  obtain ⟨D, hsize⟩ := hF.size
  let D' := K x₀ 0 ^ 40 + D
  obtain ⟨aScale, haScale, hScale⟩ := rate_rescale D' (by positivity)
  refine ⟨C₁, a' * aScale, by unfold a'; positivity, ?_⟩
  intro x hx
  let n := paddedMass x₀ (F.mass x)
  let l := level x₀ (F.mass x)
  let k := F.k x₀ x
  let g := F.g x₀ x
  let ctx := F.ctx x₀ x
  let V := F.network x g
  let P := F.procs.P ctx
  let B := F.procs.B ctx
  let τ := F.steps x g
  let S := F.stateSize x g
  let L := F.rootLabel x₀ x
  let B' := F.rootBits x₀ x
  obtain ⟨hk, hkn, hnk⟩ := plan_bounds hM.levelZero (F.mass x)
  have he := (plan_spec hM.levelZero (F.mass x)).1
  have hn : 2 ≤ n := hk.trans ((Nat.le_self_pow (by decide : 40 ≠ 0) k).trans hkn)
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hb, hmass⟩ := hsize x hx
  have hnB : n ≤ D' * F.bitSize x := by
    unfold n paddedMass
    apply max_le
    · have h₁ : K x₀ 0 ^ 40 ≤ D' := Nat.le_add_right _ _
      exact h₁.trans (Nat.le_mul_of_pos_right D' (by omega))
    · exact hmass.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have hR := rate_pos hnr
  have hcr : 1 ≤ c * rate n := by
    have h := hscale n hnr
    have h₁ := Real.one_le_rpow (show 1 ≤ (n : ℝ) by linarith) (by norm_num : 0 ≤ (399 / 400 : ℝ))
    have h₂ := log_one_le hnr
    exact (one_le_mul_of_one_le_of_one_le h₁ h₂).trans h
  have hN := hF.given x hx
  obtain ⟨T, hrun, htime⟩ := hruns F.procs F.oracle F.mass F.context x V P B τ S hN
  obtain ⟨hT, _, hS, hLen⟩ :=
    hbound n l k g V.U P B τ (Groundwork.size ctx) S x.length hn he hkn hnk.le rfl
      hN.1.is.P_pos hN.1.is.B_pos (hbudget x hx)
  let R := runRoom F x₀ C₁ room x
  have hR' : (R : ℝ) ≤ (2 : ℝ) ^ (a' * rate n) := by
    have hh := hroom x hx
    have h₁ : (2 : ℝ) ^ (a * rate n) ≤ (2 : ℝ) ^ ((a + s) * rate n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h₂ : (2 : ℝ) ^ (s * rate n) ≤ (2 : ℝ) ^ ((a + s) * rate n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hh' : ((room l L B' : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((a + s) * rate n) := hh.trans h₂
    have hbnd := hS.trans h₁
    calc
      _ ≤ (2 : ℝ) ^ ((a + s) * rate n) + (2 : ℝ) ^ ((a + s) * rate n) := by
        have hEq : R =
            (Groundwork.size ctx + S + 4 +
              (g * (P + B) + Groundwork.size ((1 : ℕ), 2 * k)) ^ C₁) + room l L B' := by
          change Groundwork.size ctx + room l L B' +
            (g * (P + B) + Groundwork.size ((1 : ℕ), 2 * k)) ^ C₁ + S + 4 = _
          ac_rfl
        rw [hEq, Nat.cast_add]
        exact add_le_add hbnd hh'
      _ = (2 : ℝ) ^ (1 + (a + s) * rate n) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold a'; linarith)
  have hgrowth : (2 : ℝ) ^ (a * rate n) ≤ (2 : ℝ) ^ (a' * rate n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right
      (by unfold a'; linarith) hR.le)
  have hrescale : (2 : ℝ) ^ (a' * rate n) ≤ (2 : ℝ) ^ ((a' * aScale) * rate (F.bitSize x)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hScale n (F.bitSize x) hnr (by exact_mod_cast hb) (by exact_mod_cast hnB))
        (by unfold a'; positivity))
  exact ⟨T, by rw [← hF.value x hx]; exact hrun,
    ((htime.trans hT).trans hgrowth).trans hrescale, hR'.trans hrescale,
    (hLen.trans hgrowth).trans hrescale⟩

/-- Compile the engine from a half-rate clique solver with a certified room bound. -/
theorem exists_tm2_of_solver {Q A C : Type} [Enc Q] [Enc A] [HasSize C] [Enc C] [Carried C]
    {M : CliqueMachine} {x₀ C₀ : ℕ} {room : ℕ → ℕ → ℕ → ℕ}
    (hM : CliqueSolver M x₀ C₀ room)
    (F : NetworkFamily Q A C) (hF : F.Certified x₀)
    (hroom : ∃ a : ℝ, 0 ≤ a ∧ ∀ x, F.valid x →
      (room (level x₀ (F.mass x)) (F.rootLabel x₀ x) (F.rootBits x₀ x) : ℝ) ≤
        (2 : ℝ) ^ (a * rate (paddedMass x₀ (F.mass x)))) :
    ∃ (N : TM2ComputableAux Bool Bool) (a : ℝ), 0 < a ∧
      (∀ k, Finite (N.tm.Γ k)) ∧ CountsWithin F N a := by
  obtain ⟨hm⟩ := machine_poly hM F.procs F.oracle hF.procs hF.oracle hF.mass hF.context
  let M' := Stepped.mapOut (machine M x₀ F.procs F.oracle F.mass F.context) encode
  let hM' : IsPolyT M' := IsPolyT.mapOut encode_poly
  obtain ⟨N, q, hfinite, htm⟩ := @CountKSat.exists_tmW M' hM'
  obtain ⟨C₁, a, ha, hrun⟩ := family_runs_with_rates hM F hF hroom
  obtain ⟨aHost, haHost, hHost⟩ := host_cost_le q a ha.le
  refine ⟨N, aHost, haHost, hfinite, fun x hx => ?_⟩
  obtain ⟨T, h, hT, hR, hLen⟩ := hrun x hx
  let R := runRoom F x₀ C₁ room x
  obtain ⟨_, hsize⟩ := hF.size
  have hb : (2 : ℝ) ≤ F.bitSize x := by exact_mod_cast (hsize x hx).1
  exact ⟨q * (T + 1) * (x.length + R + 1) ^ q,
    hHost (F.bitSize x) hb x.length T R hLen hT hR,
    htm x T R _ (Stepped.mapOut_runs h)⟩

/-- Section 5 of the Path B paper. The starting level is chosen once from the pieces theorem,
and one TM2 machine then serves every valid input in the given family. -/
theorem exists_timeEngine (Q A C : Type) [Enc Q] [Enc A] [HasSize C] [Enc C] [Carried C] :
    ∃ x₀ : ℕ, 18 ≤ x₀ ∧ ∀ (F : NetworkFamily Q A C), F.Certified x₀ →
      ∃ (N : TM2ComputableAux Bool Bool) (a : ℝ), 0 < a ∧
        (∀ k, Finite (N.tm.Γ k)) ∧ CountsWithin F N a := by
  obtain ⟨x₀, C₀, M, hM⟩ := exists_cliqueSolver
  refine ⟨x₀, hM.levelZero, fun F hF => exists_tm2_of_solver hM F hF ?_⟩
  obtain ⟨A, d, hb⟩ := hF.cost
  obtain ⟨a, ha, hbound⟩ := root_time_bound x₀ C₀ 0 A d hM.levelZero
  refine ⟨a, ha.le, fun x hx => ?_⟩
  obtain ⟨hk, hkn, hnk⟩ := plan_bounds hM.levelZero (F.mass x)
  have hn : 2 ≤ paddedMass x₀ (F.mass x) :=
    hk.trans ((Nat.le_self_pow (by decide : 40 ≠ 0) _).trans hkn)
  have he := (plan_spec hM.levelZero (F.mass x)).1
  have hN := hF.given x hx
  obtain ⟨_, hClique, _, _⟩ := hbound _ _ _ _ _ _ _ _ _ _ _ hn he hkn hnk.le rfl
    hN.1.is.P_pos hN.1.is.B_pos (hb x hx)
  exact (Nat.floor_le (by unfold cliqueCost CliqueLevels.bound; positivity)).trans hClique

/-- T2b supplies a clique evaluator with room polynomial in its unary data. -/
def PolynomialCliqueRoom (x₀ : ℕ) (room : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ j : ℕ, ∀ l L B : ℕ, 1 ≤ L → 1 ≤ B →
    room l L B ≤ (K x₀ l * (L + B)) ^ j

private theorem family_poly_room {Q A C : Type} [Enc Q] [Enc A] [HasSize C] [Enc C]
    {x₀ : ℕ} {room : ℕ → ℕ → ℕ → ℕ} (hx₀ : 18 ≤ x₀)
    (F : NetworkFamily Q A C) (hF : F.Certified x₀)
    (hroom : PolynomialCliqueRoom x₀ room) (C₁ : ℕ) :
    ∃ m : ℕ, ∀ x, F.valid x →
      x.length + runRoom F x₀ C₁ room x + 1 ≤ paddedMass x₀ (F.mass x) ^ m := by
  obtain ⟨j, hj⟩ := hroom
  obtain ⟨A, d, hbudget⟩ := hF.cost
  let p := d + A + 4
  let m := 3 * p * C₁ + 3 * p + 6 * p * j + p
  refine ⟨m + 3, fun x hx => ?_⟩
  let n := paddedMass x₀ (F.mass x)
  let l := level x₀ (F.mass x)
  let k := F.k x₀ x
  let g := F.g x₀ x
  let ctx := F.ctx x₀ x
  let P := F.procs.P ctx
  let B := F.procs.B ctx
  let τ := F.steps x g
  let S := F.stateSize x g
  let U := (F.network x g).U
  let L := F.rootLabel x₀ x
  let B' := F.rootBits x₀ x
  obtain ⟨hk, hkn, _⟩ := plan_bounds hx₀ (F.mass x)
  have he : k = K x₀ l := (plan_spec hx₀ (F.mass x)).1
  have hn : 2 ≤ n := hk.trans ((Nat.le_self_pow (by decide : 40 ≠ 0) k).trans hkn)
  have hk0 : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk
  have hg : 0 < g := by
    change 0 < bins k
    unfold bins
    exact Nat.mul_pos (by decide) (Nat.pow_pos hk0)
  have hN := hF.given x hx
  obtain ⟨_, hBase, hGroup, _, hSize, hLen⟩ :=
    root_polynomial (n := n) (k := k) (g := g) (U := U) (P := P) (B := B) (τ := τ)
      (ctx := Groundwork.size ctx) (S := S) (len := x.length)
      hn hk rfl hkn hN.1.is.P_pos (hbudget x hx)
  have hRoom : room l L B' ≤ n ^ (6 * p * j) := by
    calc
      _ ≤ (K x₀ l * (L + B')) ^ j :=
        hj l L B' (label_pos hk0 hg hN.1.is.P_pos) (bits_pos hg hN.1.is.B_pos)
      _ ≤ _ := by
        rw [← he, pow_mul]
        apply Nat.pow_le_pow_left
        have hb : (k : ℝ) * ((L : ℝ) + B') ≤ (n : ℝ) ^ (6 * p) := hBase
        exact_mod_cast hb
  have hWork : (g * (P + B) + Groundwork.size ((1 : ℕ), 2 * k)) ^ C₁ ≤ n ^ (3 * p * C₁) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hGroup C₁
  have hpow (i : ℕ) (hi : i ≤ m) : n ^ i ≤ n ^ m :=
    Nat.pow_le_pow_right (by omega) hi
  have h₁ := hRoom.trans (hpow _ (by unfold m; omega))
  have h₂ := hWork.trans (hpow _ (by unfold m; omega))
  have h₃ := hSize.trans (hpow (3 * p) (by unfold m; omega))
  have h₄ := hLen.trans (hpow _ (by unfold m; omega))
  have h₅ : 1 ≤ n ^ m := Nat.pow_pos (by omega)
  have h₆ : 5 ≤ n ^ 3 :=
    (show 5 ≤ (2 : ℕ) ^ 3 by decide).trans (Nat.pow_le_pow_left hn 3)
  calc
    _ ≤ n ^ m * 5 := by
      change x.length + (Groundwork.size ctx + room l L B' +
        (g * (P + B) + Groundwork.size ((1 : ℕ), 2 * k)) ^ C₁ + S + 4) + 1 ≤ _
      omega
    _ ≤ n ^ (m + 3) := by rw [pow_add n m 3]; exact Nat.mul_le_mul_left _ h₆

private theorem room_exp_of_poly {Q A C : Type} [Enc Q] [Enc A] [HasSize C] [Enc C]
    {x₀ : ℕ} {room : ℕ → ℕ → ℕ → ℕ} (hx₀ : 18 ≤ x₀)
    (F : NetworkFamily Q A C) (hF : F.Certified x₀)
    (hroom : PolynomialCliqueRoom x₀ room) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x, F.valid x →
      (room (level x₀ (F.mass x)) (F.rootLabel x₀ x) (F.rootBits x₀ x) : ℝ) ≤
        (2 : ℝ) ^ (a * rate (paddedMass x₀ (F.mass x))) := by
  obtain ⟨m, hm⟩ := family_poly_room hx₀ F hF hroom 0
  obtain ⟨a, ha, hlog⟩ := log_cost_le
  refine ⟨m * a, by positivity, fun x hx => ?_⟩
  let n := paddedMass x₀ (F.mass x)
  obtain ⟨hk, hkn, _⟩ := plan_bounds hx₀ (F.mass x)
  have hn : 2 ≤ n := hk.trans ((Nat.le_self_pow (by decide : 40 ≠ 0) _).trans hkn)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hRoom : room (level x₀ (F.mass x)) (F.rootLabel x₀ x) (F.rootBits x₀ x) ≤ n ^ m := by
    have hh := hm x hx
    unfold runRoom at hh
    change _ ≤ n ^ m at hh
    dsimp only at hh
    omega
  have hlog' : Real.logb 2 n ≤ a * rate n :=
    (le_mul_of_one_le_left (by have := log_one_le hn'; linarith)
      (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ n) (by norm_num : 0 ≤ (399 / 400 : ℝ)))).trans (hlog n hn')
  calc
    _ ≤ (n : ℝ) ^ m := by exact_mod_cast hRoom
    _ = (2 : ℝ) ^ (Real.logb 2 n * (m : ℝ)) := by
      rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by linarith : (0 : ℝ) < n)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by simpa only [mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_right hlog' (Nat.cast_nonneg (α := ℝ) m))

/-- Bound the total number of stack cells in every reachable configuration. -/
def FitsCells (N : TM2ComputableAux Bool Bool) (x : List Bool) (s : ℕ) : Prop :=
  letI := N.tm.kFin
  ∀ cfg : N.tm.Cfg,
    StateTransition.Reaches N.tm.step (initList N.tm (x.map N.inputAlphabet.invFun)) cfg →
      (∑ k : N.tm.K, (cfg.stk k).length) ≤ s

/-- T2a's host contract. Time and space refer to the same compiled machine and input. -/
def SpaceHost : Prop :=
  ∀ (M : Stepped (List Bool) (List Bool)) [IsPolyT M],
    ∃ (N : TM2ComputableAux Bool Bool) (q p : ℕ), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ (x w : List Bool) (T S : ℕ), M.Runs x T S w →
        Nonempty (TM2OutputsInTime N.tm (x.map N.inputAlphabet.invFun)
          (some (w.map N.outputAlphabet.invFun)) (q * (T + 1) * (x.length + S + 1) ^ q)) ∧
        FitsCells N x (p * (x.length + S + 1) ^ p)

/-- Use the same engine and time bound with the Tier 2 clique room and host certificates. -/
theorem exists_time_space_of_solver {Q A C : Type} [Enc Q] [Enc A] [HasSize C] [Enc C] [Carried C]
    {M : CliqueMachine} {x₀ C₀ : ℕ} {room : ℕ → ℕ → ℕ → ℕ}
    (hM : CliqueSolver M x₀ C₀ room) (hroom : PolynomialCliqueRoom x₀ room) (host : SpaceHost)
    (F : NetworkFamily Q A C) (hF : F.Certified x₀) :
    ∃ (N : TM2ComputableAux Bool Bool) (a : ℝ) (c d : ℕ), 0 < a ∧
      (∀ k, Finite (N.tm.Γ k)) ∧ CountsWithin F N a ∧
      ∀ x, F.valid x → FitsCells N x (c * F.bitSize x ^ d) := by
  obtain ⟨hm⟩ := machine_poly hM F.procs F.oracle hF.procs hF.oracle hF.mass hF.context
  let M' := Stepped.mapOut (machine M x₀ F.procs F.oracle F.mass F.context) encode
  let hM' : IsPolyT M' := IsPolyT.mapOut encode_poly
  obtain ⟨N, q, p, hfinite, htm⟩ := @host M' hM'
  obtain ⟨C₁, a, ha, hrun⟩ := family_runs_with_rates hM F hF (room_exp_of_poly hM.levelZero F hF hroom)
  obtain ⟨aHost, haHost, hHost⟩ := host_cost_le q a ha.le
  obtain ⟨m, hm⟩ := family_poly_room hM.levelZero F hF hroom C₁
  obtain ⟨D, hsize⟩ := hF.size
  let D' := K x₀ 0 ^ 40 + D
  have run (x : List Bool) (hx : F.valid x) :=
    hrun x hx
  refine ⟨N, aHost, p * D' ^ (m * p), m * p, haHost, hfinite, ?_, ?_⟩
  · intro x hx
    obtain ⟨T, h, hT, hR, hLen⟩ := run x hx
    let R := runRoom F x₀ C₁ room x
    have hb : (2 : ℝ) ≤ F.bitSize x := by exact_mod_cast (hsize x hx).1
    exact ⟨q * (T + 1) * (x.length + R + 1) ^ q,
      hHost (F.bitSize x) hb x.length T R hLen hT hR,
      (htm x _ T R (Stepped.mapOut_runs h)).1⟩
  · intro x hx
    obtain ⟨T, h, _, _, _⟩ := run x hx
    let R := runRoom F x₀ C₁ room x
    obtain ⟨hb, hmass⟩ := hsize x hx
    have hnB : paddedMass x₀ (F.mass x) ≤ D' * F.bitSize x := by
      unfold paddedMass
      apply max_le
      · exact (Nat.le_add_right _ D).trans (Nat.le_mul_of_pos_right D' (by omega))
      · exact hmass.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    have hPoly : p * (x.length + R + 1) ^ p ≤ p * D' ^ (m * p) * F.bitSize x ^ (m * p) := by
      calc
        _ ≤ p * (((paddedMass x₀ (F.mass x)) ^ m) ^ p) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hm x hx) _)
        _ ≤ p * (((D' * F.bitSize x) ^ m) ^ p) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hnB _) _)
        _ = _ := by rw [← pow_mul, mul_pow, mul_assoc]
    intro cfg hcfg
    exact ((htm x _ T R (Stepped.mapOut_runs h)).2 cfg hcfg).trans hPoly

end DLP.Engine
