/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Stage2JointYieldClosure
public import AuxiliaryRationalReference
public import AuxiliaryPointDensity
public import AuxiliaryActualRationalLaw
public import OriginalMainScalarObservation
public import PaperTheorem
public import Link1AcceptedClosure
public import OriginalMainOrdinaryWindows
public import OriginalMainOrdinaryEulerPrices
public import OriginalMainOrdinaryTailPrices
import all AuxiliaryRationalReference
import all AuxiliaryPointDensity
import all AuxiliaryActualRationalLaw
import all OriginalMainScalarObservation
import all PaperTheorem
import all OriginalMainOrdinaryWindows
import all OriginalMainOrdinaryEulerPrices
import all OriginalMainOrdinaryTailPrices

@[expose] public section

namespace Stage2RelaxedCarrier

open Filter Real Finset IntegerInputScales
open AuxiliaryPrintedScales AuxiliaryTaggedPopulation AuxiliaryRationalReference
open FifthIncoming
open FifthOwnRationalPopulation (timeTop workScale rootScale envLower scaleTop tops nums)
open scoped Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

/-- Remove a marked prime using a floor on that prime that is independent
of the rational smooth cutoff. The loss from removal is charged against
the cofactor density, not against the cutoff itself. -/
theorem tagged_numerator_floor (rh : RiemannHypothesis)
    {d W dA A dP P dQ Q ε : ℝ}
    (hd : 0 < d) (hW : 0 < W) (hdA : 0 < dA) (hA : 0 < A)
    (hdP : 0 < dP) (hP : 0 < P) (hdQ : 0 < dQ) (hQ : 0 < Q) (hε : 0 < ε)
    (hRoom : 1 / d / (3 * A) + ε < Q) :
    ∀ᶠ N : ℕ in atTop, ∀ q p : ℕ, 0 < p → p ≤ alphabet dP P N →
      (q = 1 ∨ q.Prime ∧ alphabet dQ Q N ≤ q) →
      let m := height d N
      let V := alphabet d W N
      let y := alphabet dA A N
      let Z := tops m V p
      0 < Z ∧ (Z : ℝ) * exp (-((1 / d / (3 * A) + ε) * H N)) / 16 ≤
        (tagNumerators q y m V p).card := by
  let loss := 1 / d / (3 * A) + ε
  let middle := (loss + Q) / 2
  have gap : 0 < middle - loss := by dsimp [middle, loss]; linarith only [hRoom]
  have below : middle < Q := by dsimp [middle, loss]; linarith only [hRoom]
  filter_upwards [
    AuxiliaryRationalNumerators.actual rh d W dA A dP P ε hd hW hdA hA hdP hP hε,
    (alphabetScale dQ Q hdQ hQ).eventually (lt_mem_nhds below),
    timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (log 16 / (middle - loss))]
    with N raw qScale hN size
  intro q p hp hpTop mode m V y Z
  obtain ⟨positive, counted⟩ := raw p hp hpTop
  have c : (Z : ℝ) * exp (-(loss * H N)) / 8 ≤ (nums y m V p).card := counted
  have mass : 0 ≤ (Z : ℝ) * exp (-(loss * H N)) := by positivity
  refine ⟨positive, ?_⟩
  rcases mode with h | ⟨hq, hFloor⟩
  · subst q
    change (Z : ℝ) * exp (-(loss * H N)) / 16 ≤ (nums y m V p).card
    linarith only [c, mass]
  have logFloor := ((lt_div_iff₀ hN).mp qScale).le.trans
    (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_le.mpr hFloor))
  have logGap := (div_le_iff₀ gap).mp size
  have qPos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have qPrice : 16 * exp (loss * H N) ≤ (q : ℝ) := by
    apply (log_le_log_iff (by positivity) qPos).mp
    rw [log_mul (by norm_num : (16 : ℝ) ≠ 0) (exp_pos _).ne', log_exp]
    linarith only [logFloor, logGap,
      show (middle - loss) * H N = middle * H N - loss * H N by ring]
  have removed : ((nums y m V p).card : ℝ) ≤
      (tagNumerators q y m V p).card + ((Z / q : ℕ) : ℝ) := by
    exact_mod_cast eraseTag q p y m V hq
  have small : ((Z / q : ℕ) : ℝ) ≤ (Z : ℝ) * exp (-(loss * H N)) / 16 := by
    calc
      _ ≤ (Z : ℝ) / (q : ℝ) := Nat.cast_div_le
      _ ≤ (Z : ℝ) / (16 * exp (loss * H N)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) qPrice
      _ = _ := by rw [exp_neg]; ring
  change (Z : ℝ) * exp (-(loss * H N)) / 16 ≤ _
  linarith only [c, removed, small]

/-- The carrier reference at an independently relaxed rational cutoff.
The marked prime floor can stay at the algebraic terminal exponent. -/
theorem relaxed_reference_floor (rh : RiemannHypothesis)
    {d W dA A dP P dQ Q Z ε : ℝ}
    (hd : 0 < d) (hW : 0 < W) (hdA : 0 < dA) (hA : 0 < A)
    (hdP : 0 < dP) (hP : 0 < P) (hdQ : 0 < dQ) (hQ : 0 < Q) (hε : 0 < ε)
    (hRoom : 1 / d / (3 * A) < Q) :
    ∀ᶠ N : ℕ in atTop, ∀ q p : ℕ, 0 < p → p ≤ alphabet dP P N →
      (q=1 ∨ q.Prime ∧ alphabet dQ Q N≤q) →
      log (p : ℝ) + log (q : ℝ) ≤ Z * H N →
      exp ((2 * W - Z - 1 / d / (3 * A) - ε) * H N) ≤
        reference q p (alphabet dA A N) (height d N) (alphabet d W N) := by
  let small := min (ε / 8) ((Q - 1 / d / (3 * A))/2)
  have hs : 0 < small := lt_min (by positivity) (half_pos (sub_pos.mpr hRoom))
  have hsCap : small ≤ ε / 8 := min_le_left _ _
  have hsQ : 1 / d / (3 * A) + small < Q := by
    have h := min_le_right (ε / 8) ((Q - 1 / d / (3 * A)) / 2)
    linarith only [hRoom, h]
  let widths := alphabet d W
  have widthTop := alphTop d W hd hW
  filter_upwards [
    tagged_numerator_floor rh hd hW hdA hA hdP hP hdQ hQ hs hsQ,
    widthTop.eventually (den rh), widthTop.eventually_gt_atTop 1,
    (alphabetScale d W hd hW).eventually (lt_mem_nhds (sub_lt_self W hs)),
    logDenCost d W small hd hW hs,
    (AuxiliaryFieldGeometry.heightTop d hd).eventually_gt_atTop 0,
    timeTop.eventually_gt_atTop 0] with N num dens big width denom heightPos hScale
  intro q p pp ppCap kind sumCap
  have qp : 0 < q := kind.elim (fun h => h ▸ Nat.zero_lt_one) (fun h => h.1.pos)
  obtain ⟨topPos, numerator⟩ := num q p pp ppCap kind
  let V := widths N
  let loss := 1 / d / (3 * A) + small
  have ref := finiteVolume qp pp heightPos big (exp_pos (-(loss * H N))).le topPos
    numerator (dens q p)
  apply le_trans _ ref
  have vp : 0 < (V : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans big)
  have lp := log_pos (Nat.one_lt_cast.mpr big)
  have pp' : 0 < (p : ℝ) := Nat.cast_pos.mpr pp
  have qp' : 0 < (q : ℝ) := Nat.cast_pos.mpr qp
  change _ ≤ (V : ℝ)^2 * exp (-(loss * H N)) / (8192 * (p : ℝ) * (q : ℝ) * log V)
  have hDen : (8192 : ℝ) * p * q * log V = ((8192 : ℝ) * log V) * (p * (q : ℝ)) := by ring
  rw [hDen]
  apply (log_le_log_iff (exp_pos _)
    (div_pos (mul_pos (pow_pos vp _) (exp_pos _)) (by positivity))).mp
  rw [log_exp, log_div (by positivity) (by positivity),
    log_mul (by positivity : (V : ℝ)^2 ≠ 0) (exp_pos _).ne',
    log_pow, Nat.cast_ofNat, log_exp,
    log_mul (by positivity : (8192 : ℝ) * log V ≠ 0) (mul_pos pp' qp').ne',
    log_mul pp'.ne' qp'.ne']
  have logWidth := ((lt_div_iff₀ hScale).mp width).le
  change (W - small) * H N ≤ log (V : ℝ) at logWidth
  have debt : log (8192 * log V) ≤ small * H N := denom
  have reserve := mul_le_mul_of_nonneg_right hsCap hScale.le
  have nonnegE := mul_nonneg hε.le hScale.le
  dsimp only [loss]
  linarith only [logWidth, debt, sumCap, reserve, nonnegE,
    show (2 * W - Z - 1 / d / (3 * A) - ε) * H N =
      2 * (W * H N) - Z * H N - (1 / d / (3 * A)) * H N - ε * H N by ring,
    show (W - small) * H N = W * H N - small * H N by ring,
    show -((1 / d / (3 * A) + small) * H N) =
      -(1 / d / (3 * A)) * H N - small * H N by ring,
    show ε / 8 * H N = (ε * H N) / 8 by ring]

private theorem carrier_space {d e K : ℝ} (hd : 0 < d) (he : 0 < e) (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, (alphabet e K N)^2 ≤ height d N ∧
      alphabet e K N ≤ 3 * height d N / 4 := by
  filter_upwards [
    AuxiliaryFieldGeometry.alphabetPower d e K (1 / 2) hd he hK (by norm_num),
    alphTop e K he hK |>.eventually_ge_atTop 2] with N bound two
  rw [← sqrt_eq_rpow] at bound
  have h := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp bound
  have exactBound : (alphabet e K N)^2 ≤ height d N := by exact_mod_cast h
  have low : 2 * alphabet e K N ≤ (alphabet e K N)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right (alphabet e K N) two
  have size := low.trans exactBound
  exact ⟨exactBound, by omega⟩

private theorem carrier_overhead {d W η : ℝ} (hd : 0 < d) (hW : 0 < W) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
      4224 * log (height d N : ℝ) * (tops (height d N) (alphabet d W N) p * alphabet d W N).size ≤
        exp (η * H N) := by
  let C := 1 / d + 1
  let K := 4224 * C * (4 * C + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [carrier_space hd hd hW, AuxiliaryFieldGeometry.logHeightBound d hd,
    (AuxiliaryFieldGeometry.heightTop d hd).eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop 1, timeTop.eventually_ge_atTop (120 * K / η^5),
    lamTop.eventually_ge_atTop 1, scaleTop.eventually_ge_atTop 1] with
    N space heightBound heightPos H1 large lam1 scale1
  intro p
  let M := height d N
  let V := alphabet d W N
  let T := tops M V p * V
  have H0 := zero_le_one.trans H1
  have work : workScale N ≤ (H N)^2 := by
    change rootScale N * H N ≤ _
    have grow : rootScale N ≤ H N :=
      le_mul_of_one_le_right (zero_le_one.trans scale1) lam1
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right grow H0
  have logBound : log (M : ℝ) ≤ C * (H N)^2 :=
    heightBound.2.2.trans (mul_le_mul_of_nonneg_left work hC.le)
  have tRoom : T ≤ M^2 := AuxiliaryActualBudget.room space.1
  have sz : (T.size : ℝ) ≤ 4 * log (M : ℝ) + 1 := by
    have h := (Nat.cast_le.mpr (Nat.size_le_size tRoom) :
      (T.size : ℝ) ≤ (M^2).size).trans (logSize (Nat.pow_pos heightPos : 0 < M^2))
    rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at h
    linarith only [h]
  have sizes : (T.size : ℝ) ≤ (4 * C + 1) * (H N)^2 := by
    nlinarith only [sz, logBound, one_le_pow₀ H1 (n := 2)]
  have logNonneg : 0 ≤ log (M : ℝ) := log_nonneg (Nat.one_le_cast.mpr heightPos)
  have hBound : 4224 * log (M : ℝ) * T.size ≤ K * (H N)^4 := by
    have h := mul_le_mul logBound sizes (Nat.cast_nonneg _) (by positivity)
    calc
      _ ≤ 4224 * ((C * (H N)^2) * ((4*C+1)*(H N)^2)) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4224)
      _ = _ := by dsimp [K]; ring
  apply hBound.trans
  have hη5 : 0 < η^5 := pow_pos hη _
  have wide := (div_le_iff₀ hη5).mp large
  have expPower := Real.pow_div_factorial_le_exp (η * H N) (mul_nonneg hη.le H0) 5
  norm_num [Nat.factorial] at expPower
  apply le_trans _ expPower
  rw [mul_pow, pow_succ (H N)]
  have paid := mul_le_mul_of_nonneg_left wide (pow_nonneg H0 4)
  linarith only [paid,
    show (H N)^4 * (120 * K) = 120 * (K * (H N)^4) by ring,
    show (H N)^4 * (H N * η^5) = η^5 * ((H N)^4 * H N) by ring]

/-- A real relaxed carrier is large except on the given exponential
fraction of Brown's sampled field, offset and root addresses. -/
theorem relaxed_carrier_concentration (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {d W dA A dP P dQ Q dUpper Upper Z ε τ : ℝ}
    (hd : 0 < d) (hW : 0 < W) (hdA : 0 < dA) (hA : 0 < A)
    (hdP : 0 < dP) (hP : 0 < P) (hdQ : 0 < dQ) (hQ : 0 < Q)
    (hdU : 0 < dUpper) (hU : 0 < Upper) (hε : 0 < ε) (hτ : 0 < τ)
    (hRoom : 1 / d / (3 * A) < Q)
    (hSlack : τ < 2 * W - Z - 1 / d / (3 * A) - ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (q p : ℕ) [NeZero q], 0 < p → p.Coprime q →
      p ≤ alphabet dP P N → q ≤ alphabet dUpper Upper N →
      (q = 1 ∨ q.Prime ∧ alphabet dQ Q N ≤ q) →
      log (p : ℝ) + log (q : ℝ) ≤ Z * H N →
      let M := height d N
      let V := alphabet d W N
      let y := alphabet dA A N
      AuxiliaryOriginalMoment.avg q M (AuxiliaryActualRationalLaw.failures q p y M V) ≤
        16 * exp (-(τ * H N)) := by
  obtain ⟨C, hC, integrated⟩ := AuxiliaryTaggedEnergy.integrated grh
  let rate := 2 * W - Z - 1 / d / (3 * A) - ε
  let η := rate - τ
  have hη : 0 < η := sub_pos.mpr hSlack
  have ratePos : 0 < rate := hτ.trans hSlack
  have heightLimit := AuxiliaryFieldGeometry.heightTop d hd
  have allowanceTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    (tendsto_natCast_atTop_atTop.comp heightLimit)
  filter_upwards [
    relaxed_reference_floor rh hd hW hdA hA hdP hP hdQ hQ hε hRoom,
    carrier_overhead hd hW hη, carrier_space hd hd hW,
    carrier_space hd hdP hP, carrier_space hd hdA hA, carrier_space hd hdU hU,
    AuxiliaryFieldGeometry.alphabetPower d d W (1/8) hd hd hW (by norm_num),
    AuxiliaryFieldGeometry.alphabetPower d dUpper Upper (1/8) hd hdU hU (by norm_num),
    heightLimit.eventually_ge_atTop 32, heightLimit.eventually AuxiliaryFieldGeometry.priceSmall,
    allowanceTop.eventually_ge_atTop (8*C), timeTop.eventually_ge_atTop (3/rate),
    timeTop.eventually_ge_atTop 0]
    with N lower budget volume pRoom yRoom qRoom vPrice qPrice M32 pPrice cPrice large H0
  intro q p _ pp pq pCap qCap mode req M V y
  have qPos : 0 < q := NeZero.pos q
  have kind : q = 1 ∨ q.Prime := mode.imp_right And.left
  let ref := reference q p y M V
  have hRef : exp (rate * H N) ≤ ref := lower q p pp pCap mode req
  have hFour : 4 ≤ ref := by
    have h := (div_le_iff₀ ratePos).mp large
    rw [mul_comm] at h
    exact (by linarith only [h, add_one_le_exp (rate * H N)] :
      (4 : ℝ) ≤ exp (rate * H N)).trans hRef
  have MReal : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hEnv : 0 < envSize M :=
    (div_pos (sq_pos_of_pos MReal) (mul_pos (by norm_num)
      (log_pos (Nat.one_lt_cast.mpr (by omega))))).trans_le (envLower rh M32 pPrice)
  have allow : ∀ Q ∈ fieldPrimes M,
      OriginalSmoothRationalGrid.allowance C Q q (tops M V p) (V+1) (keptDen V q p) ≤ 1 := by
    intro Q mem
    exact AuxiliaryFieldAllowance.finite hC M32 qPos (Nat.pow_pos (by decide))
      mem cPrice ((Nat.cast_le.mpr qCap).trans qPrice) vPrice
  have short : max (max p q) (max y V) ≤ 3*M/4 :=
    max_le (max_le (pCap.trans pRoom.2) (qCap.trans qRoom.2))
      (max_le yRoom.2 volume.2)
  have κ : exp (-(τ * H N)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hτ.le H0))
  have energy := integrated q p y M V (by omega : 0 < M) pp kind pq short
  have price := AuxiliaryTaggedBudget.finite (y:=y) (p:=p) rh qPos M32 pPrice volume.1
  have pay : AuxiliaryTaggedEnergy.price q p y M V /
      (((3*M/4 : ℕ) : ℝ) * envSize M * q) ≤ exp (-(τ * H N)) * ref^2 := by
    apply price.trans
    have h := mul_le_mul_of_nonneg_right hRef (exp_pos (-(τ * H N))).le
    rw [← exp_add, show rate * H N + -(τ * H N) = η * H N by dsimp [η]; ring] at h
    have scaled := (budget p).trans h
    exact (mul_le_mul_of_nonneg_right scaled ((exp_pos _).le.trans hRef)).trans_eq (by ring)
  exact (AuxiliaryActualRationalLaw.finite kind pq M32 hEnv κ hFour allow energy pay).1

/-- The relaxed rational reference and Brown's algebraic density bound
meet on the same physical carrier. The width and marked-prime budgets
are both at the terminal exponent B, while the rational cutoff is R. -/
theorem terminal_common_carrier_density (rh : RiemannHypothesis)
    {d B R C ε margin : ℝ} (hd : 0 < d) (hB : 0 < B) (hR : 0 < R)
    (hC : 0 ≤ C) (hε : 0 < ε) (hMargin : 0 < margin)
    (hTerminal : RelaxedAuxiliaryTree.auxTerminalLoss B R d + margin ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ q p : ℕ, 0 < p → p ≤ alphabet d B N →
      q ≤ alphabet d B N → (q = 1 ∨ q.Prime ∧ alphabet d B N ≤ q) →
      log (p : ℝ) + log (q : ℝ) ≤ B * H N →
      let M := height d N
      let V := alphabet d B N
      let y := alphabet d R N
      let Y := alphabet d B N
      ∀ Q ∈ fieldPrimes M, ∀ r ∈ offsets M, ∀ phase : ZMod q,
      ∀ point ∈ AuxiliaryTaggedPoints.points q p y M V Q r phase,
      ∀ x : ℝ,
      let X := AuxiliaryPointDensity.radius d N q Q r point
      X / (2 * (Y : ℝ)^C) ≤ x → x ≤ X →
        0 < ⌊x⌋₊ ∧ exp ((margin - 2 * ε) * H N) ≤
          reference q p y M V * (SmoothRatios.Ψ Y ⌊x⌋₊ / (⌊x⌋₊ : ℕ)) := by
  have rationalPrice : 1 / d / (3 * R) < B := by
    unfold RelaxedAuxiliaryTree.auxTerminalLoss at hTerminal
    have positive : 0 < (1 / d + d * B) / (3 * B) := by positivity
    rw [div_div, show d * (3 * R) = 3 * d * R by ring]
    linarith only [hTerminal, positive, hMargin]
  filter_upwards [
    relaxed_reference_floor rh (d:=d) (W:=B) (dA:=d) (A:=R) (dP:=d)
      (P:=B) (dQ:=d) (Q:=B) (Z:=B) hd hB hd hR hd hB hd hB hε rationalPrice,
    AuxiliaryPointDensity.actual rh d B d B d B C ε hd hB hd hB hd hB hC hε,
    timeTop.eventually_ge_atTop 0] with N rationalRate algebraicRate H0
  intro q p pp pCap qCap kind jointCap M V y Y Q hQ r hr phase point hPoint x X xLow xHigh
  have qp : 0 < q := kind.elim (fun h => h ▸ Nat.zero_lt_one) (fun h => h.1.pos)
  have geom := AuxiliaryTaggedPoints.physicalWithTag phase pp hQ hr hPoint
  have rate := algebraicRate q 1 (max y p) Q r qp Nat.zero_lt_one qCap
    (Nat.one_le_pow _ _ (by decide)) hQ hr phase point geom x
  change (X / ((1:ℕ):ℝ)) / (2 * (Y : ℝ)^C) ≤ x → x ≤ X / ((1:ℕ):ℝ) → _ at rate
  obtain ⟨xPos, alg⟩ := rate (by simpa only [Nat.cast_one, div_one] using xLow)
    (by simpa only [Nat.cast_one, div_one] using xHigh)
  refine ⟨xPos, ?_⟩
  have rat := rationalRate q p pp pCap kind jointCap
  have product := mul_le_mul rat alg (exp_pos _).le ((exp_pos _).le.trans rat)
  rw [← exp_add] at product
  apply le_trans _ product
  apply exp_le_exp.mpr
  have priced := mul_le_mul_of_nonneg_right hTerminal H0
  unfold RelaxedAuxiliaryTree.auxTerminalLoss at priced
  have swap : 1 / d / (3 * R) = 1 / (3 * d * R) := by
    rw [div_div, show d * (3 * R) = 3 * d * R by ring]
  rw [swap]
  nlinarith only [priced,
    show (margin - 2*ε) * H N = margin * H N - 2*(ε*H N) by ring,
    show (2*B - B - 1/(3*d*R) - ε) * H N =
      B*H N - (1/(3*d*R))*H N - ε*H N by ring,
    show -(((1/d+d*B)/(3*B)+ε)*H N) = -((1/d+d*B)/(3*B))*H N - ε*H N by ring,
    show (1/(3*d*R)+(1/d+d*B)/(3*B)+margin)*H N =
       (1/(3*d*R))*H N + ((1/d+d*B)/(3*B))*H N + margin*H N by ring]

/-- Transfer a positive central-window count to the actual unrounded
coefficient law on the marked public root. PointData can come from the
relaxed rational carrier, with the algebraic and rational tests separate. -/
theorem relaxed_point_ideal_hit {n q y M V Q r : ℕ} [Fact q.Prime] {σ : ℝ}
    (hσ : 1 ≤ σ) (f : FieldIncidences.Form (n+2)) (hq : 2 < q)
    {phase : ZMod q} (hPhase : admissible q Q r phase)
    {v : ℕ × ℕ} (hv : FifthChildAlgebra.PointData q y M V Q r phase v)
    (hFine : FifthSourceIdealPair.scalarError v σ < 1)
    (hFactor : (1 + FifthSourceIdealPair.scalarError v σ)^(n+1) /
      (1 - FifthSourceIdealPair.scalarError v σ)^(n+1) ≤ 2)
    (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j ∧ F j ≤ 1)
    (J : Finset ℤ) (density κ : ℝ) :
    let root := FifthChildAnyModulus.scalarRoot f hq hPhase hv
    let S := FifthSourceIdealPair.scalarWidth n v σ
    let T := FifthSourceIdealPair.dividedWidth root S
    let h := (root.h.natAbs : ℝ)
    let center := FifthSourceIdealPair.center root
    0 < T / h → GaussianFibres.thetaError (T / h) ≤ 1/2 →
    (∀ i ∈ J, |GaussianSlice.pos root.x₀ h i - center| ≤ 4 * T) →
    κ * density * (T / h) ≤ ∑ i ∈ J, F (PhysicalCentralRows.physical root.x₀ root.h.natAbs i).natAbs →
    (exp (-(16 * Real.pi)) * κ / 4) * density ≤
      FibreWeights.conditioned (CoefficientLaw.raw σ) id
        (FifthChildRootLaw.event (Q:=Q) (r:=r) f phase)
        (fun a => F (FifthChildPointCase.value q Q r f v a)) := by
  intro root S T h center pos flat within count
  have hIdeal := OriginalMainScalarObservation.idealAt hσ f hq hPhase hv hFine hFactor F hF J flat within
  apply le_trans _ hIdeal
  have priced := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left count (exp_pos (-(16*Real.pi))).le)
    (by positivity : 0 ≤ 4 * (T/h))
  have eq : exp (-(16 * Real.pi)) * (κ * density * (T/h)) / (4*(T/h)) =
      (exp (-(16 * Real.pi)) * κ / 4) * density := by
    set ratio := T/h
    field_simp [pos.ne']
  exact eq.symm.le.trans priced

/-- Brown's ordinary progression estimate supplies the whole central
Gaussian window at a parameterized algebraic cutoff. The hypotheses
refer only to the native mesh and its spectral price, independently of
the rational smoothness cutoff that selected the candidate. -/
theorem native_progression_core_floor (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (e h : ℕ) (origin : ℤ) (T c : ℝ),
      0 < h → h ≤ N → (h.size : ℝ) ≤ 8*workScale N → 0 < T →
      let Y := OriginalUniformSignedScales.levelY e
      let X := 8*(N.size : ℝ)^11*T
      let u := log X / Y
      let k := ⌈u⌉₊
      let f := OriginalMainOrdinaryWindows.smallWidth N.size k
      let y : ℕ := 2^e
      let d := SmoothRatios.Ψ y X / X
      H N ≤ 2*Y → Y ≤ 20*workScale N →
      rootScale N/10 ≤ u → u ≤ 3*rootScale N →
      |c| ≤ X/2 → (PhysicalCentralRows.residue (OriginalMainOrdinaryWindows.reflect c * origin) h).Coprime h →
      4 * exp (-H N) ≤ d →
      (workScale N + rootScale N * Y)/10 ≤ 15*log X - 33*log ((h : ℝ)/f) →
      (1/512 : ℝ)*d*(T/h) ≤
        ∑ i ∈ GaussianSlice.window T h origin c 4,
          ScalarPopulations.ordinary y (PhysicalCentralRows.physical origin h i).natAbs := by
  let grhAbel : CharacterAbel.GRH := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨C, C0, phase⟩ := OrdinaryUnitWindowMobius.pricedPhase rh grhAbel
  obtain ⟨U, phase⟩ := eventually_atTop.mp phase
  filter_upwards [
    OriginalUniformSignedScales.saddleScale 20 U (by norm_num),
    OriginalMainOrdinaryWindows.overhead, OriginalMainNearScale.rowLengths C C0,
    OriginalMainOrdinaryEulerPrices.prices, OriginalMainOrdinaryTailPrices.prices,
    timeTop.eventually_ge_atTop 120, scaleTop.eventually_ge_atTop 1] with
    N saddle overhead price euler tails big scale
  intro e h origin T c hp hN hSize Tp Y X u k f y d hY hYmax uLo uHi center unit density spectrum
  have Hpos : 0 < H N := (by norm_num : (0 : ℝ) < 120).trans_le big
  have Ypos : 0 < Y := by linarith only [hY, Hpos]
  have uPos : 0 < u := (by linarith only [scale] : 0 < rootScale N/10).trans_le uLo
  have ⟨two, kp, uk, fp, f1, Ap, bigA, etaA, power⟩ := overhead u uLo uHi
  let A := 512*(N.size:ℝ)^11*(k:ℝ)
  let len := PhysicalCentralRows.length ((N.size : ℝ)*(f*T))
  let β := SmoothRatios.saddle e (u*Y)
  let a := PhysicalCentralRows.residue (OriginalMainOrdinaryWindows.reflect c * origin) h
  let g := OriginalMainOrdinaryTailPrices.cutoff N
  let req := PhysicalPointTest.Request.ordinary (e:=e)
  have s := saddle e u (by
      change rootScale N ≤ 20*u
      linarith only [uLo, uPos]) (by
      change u ≤ 20*rootScale N
      linarith only [uHi, scale]) (by linarith only [hY, Ypos]) hYmax
  obtain ⟨wide, uSize, fit, fourth, betaL, betaU, betaGap⟩ := s
  have p := price h 1 1 T f f Y req hp (by omega) Tp fp le_rfl f1 Ypos.le rfl
    (by simpa only [Nat.cast_one, log_one, mul_zero, sub_zero] using spectrum)
  have ⟨T4, cover, strip, lenPos, mesh⟩ :=
    OriginalMainOrdinaryWindows.mesh N.size k two kp c T u uPos uk center p.1
  have Xpos : 0 < X := mul_pos (mul_pos (by norm_num)
    (pow_pos (Nat.cast_pos.mpr (by omega : 0 < N.size)) _)) Tp
  have expEq : exp (u*Y) = X := by
    change exp (log X / Y * Y) = X
    rw [div_mul_cancel₀ _ Ypos.ne', exp_log Xpos]
  have d0 : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) Xpos.le
  refine OriginalMainOrdinaryWindows.lowerFromRows origin h k len hp c T d
    (ScalarPopulations.ordinary y) (fun _ => by unfold ScalarPopulations.ordinary; split <;> norm_num)
    T4 d0 strip cover ?_
  intro i hi
  let x := OriginalMainOrdinaryWindows.start c T len i
  obtain ⟨xPos, xLower, xUpper, ratioLo, ratioHi, lengthBound⟩ := mesh i hi
  have threshold : ((x+len:ℕ):ℝ)≤(len:ℝ)*exp (H N) := by
    apply lengthBound.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (log_le_iff_le_exp Ap).mp
    linarith only [bigA, Hpos]
  obtain ⟨gPos, tail1, tail2⟩ := tails h x len d hp hSize (by linarith only [density, exp_pos (-H N)]) threshold
  obtain ⟨bezout, precision⟩ := euler y h u Y β hp hN uLo uHi hY betaL betaU betaGap
  have xR : 0 < (x : ℝ) := Nat.cast_pos.mpr xPos
  have xz : (x : ℝ) ≤ X := (Nat.cast_le.mpr (Nat.le_add_right x len)).trans xUpper
  have rad : X / x ≤ A := by
    apply (div_le_iff₀ xR).2
    have xx : T/4 ≤ (x : ℝ) := xLower
    have aPositive : 0 < A := Ap
    have q : A*(T/4) ≤ A * (x : ℝ) := mul_le_mul_of_nonneg_left xx aPositive.le
    have id : A*(T/4)=16*(k:ℝ)*X := by dsimp [A, X]; ring
    rw [id] at q
    have k1 : (1:ℝ)≤k := Nat.one_le_cast.mpr kp
    have grow : X ≤ 16*(k:ℝ)*X := le_mul_of_one_le_left Xpos.le (by linarith only [k1])
    exact grow.trans q
  have radLog : log X - log (x : ℝ) ≤ log A := by
    have p := log_le_log (div_pos Xpos xR) rad
    rwa [log_div Xpos.ne' xR.ne'] at p
  have logG : log (g:ℝ)≤21*H N := by
    have q := Nat.ceil_lt_add_one (exp_pos (20*H N)).le
    change (g:ℝ)<exp (20*H N)+1 at q
    have one := one_le_exp (by positivity : 0 ≤ 20*H N)
    have upper : (g:ℝ)≤2*exp (20*H N) := by linarith only [q, one]
    have l := log_le_log (Nat.cast_pos.mpr gPos) upper
    rw [log_mul (by norm_num) (exp_ne_zero _), log_exp] at l
    linarith only [l, big, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have shift (j : ℕ) (hj : j ∈ h.divisors.filter (SmoothIntervals.smooth y)) (jCap : j ≤ g) :
      |log (X / ((x:ℝ)/j))| ≤ Y*(TiltedPrimeBand.L u)^5 := by
    have jpos : 0 < (j:ℝ) := Nat.cast_pos.mpr
      (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hj).1).1 hp)
    have jOne : (1:ℝ)≤j := Nat.one_le_cast.mpr (Nat.cast_pos.mp jpos)
    have subX : (x:ℝ)/j≤X := (div_le_self xR.le jOne).trans xz
    rw [abs_of_nonneg (log_nonneg ((one_le_div (div_pos xR jpos)).mpr subX)),
      log_div Xpos.ne' (div_pos xR jpos).ne', log_div xR.ne' jpos.ne']
    have jLog := (log_le_log jpos (Nat.cast_le.mpr jCap)).trans logG
    have bigA' : log A ≤ H N/2 := bigA
    have h1 : log X - (log (x : ℝ) - log (j : ℝ)) ≤ log A + 21*H N := by
      linarith only [radLog, jLog]
    have h2 : log A + 21*H N ≤ 44*Y := by
      linarith only [bigA', hY, Ypos]
    have wide := mul_le_mul_of_nonneg_right power Ypos.le
    exact h1.trans (h2.trans (by simpa only [mul_comm] using wide))
  have r0 : exp (-(TiltedLimits.eta u))≤(len:ℝ)/x := by
    apply le_trans _ ratioLo
    rw [exp_neg, one_div]
    exact inv_anti₀ Ap ((log_le_iff_le_exp Ap).mp etaA)
  have loss : PhysicalSignedPhase.discrepancy (.ordinary (y:=y)) C h x len≤((len:ℝ)/h)*d/8 := by
    apply (p.2.2.2.2 x xUpper).trans
    have small : exp (-H N)/2≤d/8 := by linarith only [density]
    exact (by ring : ((len:ℝ)/h)*exp (-H N)/2=((len:ℝ)/h)*(exp (-H N)/2)).le.trans
      ((mul_le_mul_of_nonneg_left small (by positivity : 0≤(len:ℝ)/h)).trans_eq (by ring))
  have take := phase u uSize e x len h g a wide xPos lenPos hp gPos unit
  have eq : exp (u * log ((2 ^ e : ℕ) : ℝ)) = X := expEq
  simp only [eq] at take
  exact take xz betaL betaU fit fourth r0 ratioHi shift bezout precision tail1 tail2 loss

end Stage2RelaxedCarrier

#print axioms Stage2RelaxedCarrier.tagged_numerator_floor
#print axioms Stage2RelaxedCarrier.relaxed_reference_floor
#print axioms Stage2RelaxedCarrier.relaxed_carrier_concentration
#print axioms Stage2RelaxedCarrier.terminal_common_carrier_density
#print axioms Stage2RelaxedCarrier.relaxed_point_ideal_hit
#print axioms Stage2RelaxedCarrier.native_progression_core_floor
