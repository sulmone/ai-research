/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Stage2RelaxedCarrier
public import Wave3GMainRowLengths

@[expose] public section

namespace Wave3GMainTerminalProgression

open Filter Real Finset IntegerInputScales
open FifthOwnRationalPopulation (timeTop workScale rootScale scaleTop)
open scoped Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

/-- The ordinary terminal progression at the Main field's
smaller spectral reserve, before the finite field law is applied. -/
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
      (workScale N + rootScale N * Y)/20 ≤ 15*log X - 33*log ((h : ℝ)/f) →
      (1/512 : ℝ)*d*(T/h) ≤
        ∑ i ∈ GaussianSlice.window T h origin c 4,
          ScalarPopulations.ordinary y (PhysicalCentralRows.physical origin h i).natAbs := by
  let grhAbel : CharacterAbel.GRH := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨C, C0, phase⟩ := OrdinaryUnitWindowMobius.pricedPhase rh grhAbel
  obtain ⟨U, phase⟩ := eventually_atTop.mp phase
  filter_upwards [
    OriginalUniformSignedScales.saddleScale 20 U (by norm_num),
    OriginalMainOrdinaryWindows.overhead, Wave3GMainRowLengths.rowLengths C C0,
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

end Wave3GMainTerminalProgression

#print axioms Wave3GMainTerminalProgression.native_progression_core_floor
