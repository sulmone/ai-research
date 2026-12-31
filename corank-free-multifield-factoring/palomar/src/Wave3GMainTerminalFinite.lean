/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainTerminalIdeal

@[expose] public section

noncomputable section
namespace Wave3GMainTerminalFinite

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales FifthIncoming FifthSourceIdealPair
open TenScreenSchedule Wave3GMainTerminalRoom
open Stage2PhysicalScales (pointConstant pointConstant_pos)
open scoped Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

theorem rounded_root_transfer {δ K C : ℝ} (dp : 0 < δ) (du : δ < 2) (K0 : 0 ≤ K)
    (C0 : 0 < C)
    (σ : ℕ→ℕ) (σAbove : ∀ᶠ N in atTop, noise N≤σ N) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q Q r : ℕ) [Fact q.Prime],
    n+2 = ActualFieldDegree.degree δ N → 2 < q → log (q:ℝ) ≤ K*H N →
    ∀ (f : FieldIncidences.Form (n+2)) (s : ZMod q), admissible q Q r s →
    ∀ (F : (Fin (n+2) → ℤ) → ℝ), (∀ x, |F x| ≤ 1) → ∀ a : ℝ, a ≤ 1 →
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    C * exp (-(a*H N)) ≤ FibreWeights.conditioned (CoefficientLaw.raw (σ N:ℝ)) id R F →
    1/(4*(q:ℝ)) ≤ OriginalSignedRootTape.finiteMass N.size (σ N) R ∧
    (C/2) * exp (-(a*H N)) ≤ OriginalSignedRootTape.finiteMean N.size (σ N) R F := by
  let E := K+1
  have E0 : 0 < E := by dsimp [E]; linarith only [K0]
  have KE : K < E := lt_add_one _
  filter_upwards [PhysicalAuxiliaryBaseCenter.scales δ dp du,
    PhysicalAuxiliaryLatticeTail.room δ E dp E0, (alphabetScale δ E dp E0).eventually (lt_mem_nhds KE),
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    OriginalSignedRootTape.precisionRate 1 zero_le_one, IntegerInputScales.geometry,
    timeTop.eventually_gt_atTop 0, timeTop.eventually_ge_atTop (-log (C/2)),
    eventually_gt_atTop (0:ℕ),σAbove]
    with N degBox room cap large precision geo H0 Hbig np σa
  intro n q Q r _ deg q2 qU f s adm F bounded a aU R ideal
  have qp : 0 < q := by omega
  have q0 : 0 < (q:ℝ) := Nat.cast_pos.mpr qp
  let j := (N.size:ℝ)
  have jp : 0 < j := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have jBig : 2000 ≤ j := by
    dsimp only [j]
    exact_mod_cast large
  have degPos : 0 < ActualFieldDegree.degree δ N :=
    (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have mN : height δ N ≤ N := by
    apply Nat.floor_le_of_le
    have expo : 1/(ActualFieldDegree.degree δ N:ℝ) ≤ 1 :=
      (div_le_iff₀ (Nat.cast_pos.mpr degPos)).mpr (by
        simpa using (Nat.one_le_cast.mpr degPos : (1:ℝ) ≤ ActualFieldDegree.degree δ N))
    simpa only [rpow_one] using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr np) expo
  have dj : n+2 ≤ N.size := by
    by_contra! bad
    have power := Nat.pow_le_pow_right (by decide : 0<2) bad.le
    exact not_le_of_gt (Nat.lt_size_self N) (power.trans ((deg ▸ degBox.1).trans mN))
  let V := alphabet δ E N
  have vp : 0 < (V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have v1 : (1:ℝ) ≤ V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have s6 : (1:ℝ) ≤ sqrt 6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have qV : (q:ℝ) ≤ V :=
    (log_le_log_iff q0 vp).mp (qU.trans ((lt_div_iff₀ H0).mp cap).le)
  have spread : j ≤ (noise N:ℝ)/q := by
    apply (le_div_iff₀ q0).mpr
    calc
      _ ≤ j * (V:ℝ)^2 := mul_le_mul_of_nonneg_left
        (qV.trans (le_self_pow₀ v1 (by decide))) jp.le
      _ ≤ (j*sqrt 6)*(V:ℝ)^2 := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right jp.le s6) (sq_nonneg _)
      _ ≤ _ := room
  have jq : q ≤ 2^N.size := by
    have qNoise : q ≤ noise N := Nat.cast_le.mp
      ((one_le_div (by exact q0)).mp ((by linarith only [jBig] : 1 ≤ j).trans spread))
    apply qNoise.trans
    unfold noise
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.ceil_le.mpr
    exact (sqrt_le_iff).mpr ⟨jp.le,le_self_pow₀ (by linarith only [jBig] : 1 ≤ j) (by decide)⟩
  have widened : j≤(σ N:ℝ)/q := spread.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr σa) q0.le)
  have flat : 2 ≤ (σ N:ℝ)/q := (by linarith only [jBig] : 2 ≤ j).trans widened
  have wide : log (1024*((n+2:ℕ):ℝ)+1024) ≤ Real.pi*((σ N:ℝ)/q)^2 := by
    have bound := log_le_sub_one_of_pos (by positivity : 0<(1024:ℝ)*((n+2:ℕ):ℝ)+1024)
    have dj' : ((n+2:ℕ):ℝ) ≤ j := Nat.cast_le.mpr dj
    have quad := mul_le_mul_of_nonneg_right jBig jp.le
    have lj : log (1024*((n+2:ℕ):ℝ)+1024) ≤ j^2 := by nlinarith only [bound,dj',quad,jBig]
    exact lj.trans ((pow_le_pow_left₀ jp.le widened 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Real.pi_gt_three])))
  obtain ⟨mass,_,compare⟩ := OriginalSignedRootTape.affineRoot N.size (σ N)
    ((by decide : 64≤2000).trans large) ((Nat.pow_pos (by decide) : 0<noise N).trans_le σa) dj jq q2 f s adm flat wide F bounded
  refine ⟨mass,?_⟩
  change |OriginalSignedRootTape.finiteMean N.size (σ N) R F -
    FibreWeights.conditioned (CoefficientLaw.raw (σ N:ℝ)) id R F| ≤ _ at compare
  have dSmall : (D N)^(-8*IntegerInputScales.B N) ≤ 1 := by
    have B0 : 0 ≤ IntegerInputScales.B N := by unfold IntegerInputScales.B; positivity
    exact rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [B0])
  have debt : 16*(q:ℝ)*exp (-((N.size:ℝ)^10)) ≤ (exp (-H N))^2 := by
    have threshold : exp (-1*H N) ≤ exp (-H N) := by rw [neg_one_mul]
    have price := precision q qp jq (exp (-H N)) threshold
    exact price.trans (mul_le_of_le_one_right (sq_nonneg (exp (-H N))) dSmall)
  have pay : (exp (-H N))^2 ≤ (C/2)*exp (-(a*H N)) := by
    have C2 : 0 < C/2 := half_pos C0
    rw [pow_two, ←exp_add, ←exp_log C2, ←exp_add, exp_le_exp]
    linarith only [Hbig,H0,mul_le_mul_of_nonneg_right aU H0.le]
  have loss := (abs_le.mp (compare.trans (debt.trans pay))).1
  have half : (C/2)*exp (-(a*H N)) + (C/2)*exp (-(a*H N)) =
      C*exp (-(a*H N)) := by ring
  linarith only [ideal,loss,half]


/-- The same point estimate on Brown's original bounded, rounded
coefficient tape, conditional on its admissible marked root. -/
theorem rooted_point_finite (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) {b : ℝ}
    (lo : A_10 ≤ b) (hi : b ≤ 24/25)
    (K ε : ℝ) (K0 : 0 ≤ K) (eps : 0 < ε) (small : ε ≤ 1/100)
    (σ : ℕ→ℕ) (σPos : ∀ᶠ N in atTop, 0<σ N)
    (σLimit : Tendsto (fun N => log (σ N:ℝ)/workScale N) atTop (𝓝 mainNoiseRate))
    (σAbove : ∀ᶠ N in atTop, noise N≤σ N) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q p y Q r : ℕ) [Fact q.Prime],
    let δ := delta_10
    let M := height δ N
    let V := alphabet δ b N
    n+2 = ActualFieldDegree.degree δ N → 2 < q → 0 < p → log (q:ℝ) ≤ K*H N →
    Q ∈ fieldPrimes M → r ∈ offsets M →
    ∀ (s : ZMod q), admissible q Q r s →
    ∀ (v : ℕ × ℕ), v ∈ AuxiliaryTaggedPoints.points q p y M V Q r s →
    N.Coprime (rationalHeight Q r v) →
    ∀ c e : ℕ → ℤ,
    FifthBaseCenter.homogeneous c (ActualFieldDegree.degree δ N) (r:ℤ) (Q:ℤ) = N →
    (∀ j : ℕ, 0 < j → j ≤ ActualFieldDegree.degree δ N → |(c j:ℝ)| ≤ (Q:ℝ)/2) →
    (∀ j : ℕ, 0 ≤ e j ∧ e j ≤ 1) →
    let f := FifthSourcePairCase.fixed n Q r c e
    FieldIncidences.evaluation f (r,Q) = N →
    IsCoprime (FieldIncidences.evaluation f v) (2:ℤ) →
    let test := fun a => ScalarPopulations.ordinary (alphabet δ b N)
      (FifthChildPointCase.value q Q r f v a)
    1/(4*(q:ℝ)) ≤ OriginalSignedRootTape.finiteMass N.size (σ N)
      (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) ∧
    (pointConstant/2)*exp (-(((1/δ+δ*b+mainNoiseRate)/(3*b)+ε)*H N)) ≤
      OriginalSignedRootTape.finiteMean N.size (σ N)
        (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) test := by
  let δ := delta_10
  have dp : 0<δ := by norm_num [δ,delta_10]
  have du : δ<2 := by norm_num [δ,delta_10]
  have rate : (1/δ+δ*b+mainNoiseRate)/(3*b)+ε ≤ 1 := by
    have loss := (resident_room (B:=b) (R:=100) lo le_rfl).1
    unfold mainTerminalLoss at loss
    dsimp only [δ]
    have pos : 0<1/(3*delta_10*100) := by norm_num [delta_10]
    linarith only [loss,small,pos]
  filter_upwards [Wave3GMainTerminalIdeal.rooted_point_ideal rh grh lo hi K ε K0 eps small
      σ σPos σLimit σAbove,
    rounded_root_transfer dp du K0 pointConstant_pos σ σAbove] with N ideal finite
  intro n q p y Q r _ δ' M V dn q2 pp qU hQ hr s adm v hv cop c e anch digits corr f ev parity test
  have idealFloor := ideal n q p y Q r dn q2 pp qU hQ hr s adm v hv cop c e anch digits corr ev parity
  have bounded (x : Fin (n+2) → ℤ) : |test x| ≤ 1 := by
    dsimp only [test,ScalarPopulations.ordinary]
    split <;> norm_num
  have lower := finite n q Q r dn q2 qU f s adm test bounded _ rate idealFloor
  exact lower

end Wave3GMainTerminalFinite

#print axioms Wave3GMainTerminalFinite.rounded_root_transfer
#print axioms Wave3GMainTerminalFinite.rooted_point_finite
