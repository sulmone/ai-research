/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainEarlyPopulation
public import MainRoutedPoolPrices
import all MainRoutedPoolPrices

@[expose] public section

noncomputable section
namespace Wave3GMainPooledCells

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthIncoming
open MainRoutedPooledCells RationalGridEnergy
open FifthIncomingAllPrimes (tagDeletion)
open scoped Classical Topology
set_option maxHeartbeats 3800000
set_option maxRecDepth 13000

/-- Deleting the multiples of the child prime retains at least
half of the actual smooth rational numerator population. -/
theorem tag_half (rh : RiemannHypothesis) :
    ∀ᶠ N in atTop, ∀ (M V p q : ℕ), 0<V → p.Prime → q.Prime →
    workScale N  ≤  log (M:ℝ) → log (M:ℝ)  ≤  (5/4:ℝ)*workScale N →
    workScale N/300 ≤ log (V:ℝ) → log (V:ℝ) ≤ (9/20:ℝ)*workScale N →
    log (p:ℝ) ≤ (5/9:ℝ)*workScale N →
    workScale N/5000 ≤ 2*log (V:ℝ)-log (p:ℝ) →
    (3/100:ℝ)*H N ≤ log (q:ℝ) →
    let y := rationalCutoff N
    ((nums y M V p).card:ℝ)/2 ≤ (tagNumerators q y M V p).card := by
  obtain ⟨u₀,valid⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [Wave3GMainEarlyPopulation.ranges,Wave3GMainEarlyPopulation.logDensitySharp rh,
    scaleTop.eventually_ge_atTop (4096*u₀),timeTop.eventually_ge_atTop 1000]
    with N ranges density big Hbig
  intro M V p q vp pp qp mL mH vL vH pH volume qL y
  obtain ⟨_,_,e64,_,X1,_,_,_,ul,uh,uy,yu,eq,_,_⟩ := ranges M V p vp pp mL mH vL vH pH volume
  let X := (tops M V p:ℝ)
  let u := log X/log (y:ℝ)
  let A := ((nums y M V p).card:ℝ)
  let Z := ((tagNumerators q y M V p).card:ℝ)
  have Xp : 0<X := Nat.cast_pos.mpr X1
  have qp' : 0<(q:ℝ) := Nat.cast_pos.mpr qp.pos
  have lu : u₀ ≤ u := by change rootScale N ≤ 4096*u at ul; linarith only [ul,big]
  have AP : SmoothRatios.Ψ y X/8 ≤ A :=
    (valid u lu (rationalBits N) M V p e64 uy yu eq).1
  have pp' : 0<SmoothRatios.Ψ y X/X :=
    div_pos (SmoothRatios.positive (by dsimp only [X]; exact_mod_cast X1)) Xp
  have den := (le_log_iff_exp_le pp').mp (density M V p vp pp mL mH vL vH pH volume)
  have abs := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right den (by norm_num : (0:ℝ) ≤ 8))) Xp.le
  have lower : X*exp (-(2/100:ℝ)*H N) ≤ A := by
    have expCost : exp (-(2/100:ℝ)*H N) ≤ exp (-(1/100:ℝ)*H N)/8 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
      have id : exp (-(2/100:ℝ)*H N)*8=exp (-(2/100:ℝ)*H N+log 8) := by
        rw [exp_add,exp_log (by norm_num : (0:ℝ)<8)]
      rw [id]
      apply exp_le_exp.mpr
      linarith only [Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
    apply (mul_le_mul_of_nonneg_left expCost Xp.le).trans
    apply le_trans _ AP
    exact (le_of_eq (by ring)).trans (abs.trans_eq (by field_simp [Xp.ne']))
  have qa : 2*exp ((2/100:ℝ)*H N) ≤ (q:ℝ) :=
    (log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) qp').mp (by
      rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
      linarith only [qL,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have qd : X/(q:ℝ) ≤ X*exp (-(2/100:ℝ)*H N)/2 := calc
    _  ≤  X/(2*exp ((2/100:ℝ)*H N)) :=
      div_le_div_of_nonneg_left Xp.le (mul_pos (by norm_num) (exp_pos _)) qa
    _ = _ := by rw [show -(2/100:ℝ)*H N=-((2/100:ℝ)*H N) by ring,exp_neg]; ring
  have h := tagDeletion (y:=y) (M:=M) (V:=V) qp pp
  have diff : A ≤ Z+((tops M V p/q:ℕ):ℝ) := by dsimp only [A,Z]; exact_mod_cast h
  have bound : ((tops M V p/q:ℕ):ℝ) ≤ X/(q:ℝ) := by
    apply (le_div_iff₀ qp').mpr
    dsimp only [X]
    exact_mod_cast Nat.div_mul_le_self (tops M V p) q
  linarith only [lower,qd,diff,bound]

/-- The actual marked source cells are controlled by the same
finite RH numerator cells after deleting multiples of the mark. -/
theorem caps (rh : RiemannHypothesis) :
    ∀ᶠ N in atTop, ∀ (M V P q : ℕ), q.Prime → 32 ≤ V →
    workScale N ≤ log (M:ℝ) → log (M:ℝ) ≤ (5/4:ℝ)*workScale N →
    workScale N/300 ≤ log (V:ℝ) → log (V:ℝ) ≤ (9/20:ℝ)*workScale N →
    (∀p∈sourcePrimes P, log (p:ℝ) ≤ (5/9:ℝ)*workScale N ∧
      workScale N/5000 ≤ 2*log (V:ℝ)-log (p:ℝ)) →
    (3/100:ℝ)*H N ≤ log (q:ℝ) → rationalCutoff N ≤ P →
    let y := rationalCutoff N
    let J := mesh N
    (∀i,((numCell q y J M V P i).card:ℝ) ≤ 4096*(pooledNumerators q y M V P).card/(J:ℝ)) ∧
    (∀k,((denCell J V k).card:ℝ) ≤ 64*(childDenominators V).card/(J:ℝ)) := by
  obtain ⟨u0,cells⟩ := eventually_atTop.mp (numeratorCellFromRH rh)
  filter_upwards [Wave3GMainEarlyPopulation.ranges,tag_half rh,Wave3GMainEarlyPopulation.widthMargins,
    meshRanges,scaleTop.eventually_ge_atTop (4096*u0)] with N input half width meshInfo large
  intro M V P q qp v32 mL mH vL vH tags qL yP y J
  have J0 : 0<(J:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le meshInfo.1)
  have vp : 0<V := (by decide : 0<32).trans_le v32
  have ⟨meshV,priceV⟩ := width V v32 vL
  refine ⟨?_,fun k => denominatorCell rh (Nat.cast_pos.mp J0) meshV v32 priceV k⟩
  intro i
  rw [numCell_card yP,pooledCard yP,Nat.cast_sum,Nat.cast_sum,Finset.mul_sum,Finset.sum_div]
  apply sum_le_sum
  intro p hp
  have pp := (sourcePrimeData hp).1
  obtain ⟨pH,vol⟩ := tags p hp
  obtain ⟨_,_,e64,_,xp,_,_,_,ul,uh,uy,yu,eq,_,_⟩ := input M V p vp pp mL mH vL vH pH vol
  let u := log (tops M V p:ℝ)/log (y:ℝ)
  have big : u0 ≤ u := by change rootScale N ≤ 4096*u at ul; linarith only [ul,large]
  obtain ⟨ra,rb⟩ := meshInfo.2.2 u ul uh
  have a := cells u big (rationalBits N) J M V p e64 meshInfo.1 pp.pos xp uy yu eq ra rb i
  have sub : cofactors q y J M V p i⊆cell (nums y M V p) (numeratorBin J M V p) i := by
    intro k hk
    obtain ⟨kn,hi⟩ := mem_filter.mp hk
    obtain ⟨kr,sm,_⟩ := mem_filter.mp kn
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨kr,sm,Nat.coprime_one_right _⟩,hi⟩
  let A : ℝ := (nums y M V p).card
  let B : ℝ := (tagNumerators q y M V p).card
  have h : A/2 ≤ B := half M V p q vp pp qp mL mH vL vH pH vol qL
  have cut : A ≤ 2*B := calc
    A = 2*(A/2) := by ring
    _  ≤  2*B := mul_le_mul_of_nonneg_left h (by norm_num)
  have inc : ((cofactors q y J M V p i).card:ℝ) ≤ 
      (cell (nums y M V p) (numeratorBin J M V p) i).card :=
    Nat.cast_le.mpr (card_le_card sub)
  change ((cofactors q y J M V p i).card:ℝ) ≤ 4096*B/(J:ℝ)
  calc
    _  ≤  _ := inc
    _  ≤  2048*A/(J:ℝ) := a
    _  ≤  4096*B/(J:ℝ) := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left cut (by norm_num : (0:ℝ) ≤ 2048)).trans_eq (by ring)) J0.le

theorem poolByTag {M y q P V : ℕ} (qp : 0<q) (mp : 0<M) (yp : y ≤ P) :
    (q:ℝ)*sourceReference q (y) (M) V P=∑p∈sourcePrimes P,
      ((tagNumerators q (y) (M) V p).card:ℝ)*(FifthOwnRationalPopulation.dens V).card/(M:ℝ) := by
  have q0 : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr qp.ne'
  have M0 : (M:ℝ)≠0 := Nat.cast_ne_zero.mpr mp.ne'
  unfold sourceReference
  rw [pooledCard yp,Nat.cast_sum]
  calc
    _ = (∑p∈sourcePrimes P,((tagNumerators q (y) (M) V p).card:ℝ))*(FifthOwnRationalPopulation.dens V).card/(M:ℝ) := by
      unfold FifthOwnRationalPopulation.dens
      field_simp [q0,M0]
    _ = _ := by simp only [sum_mul,sum_div]

/-- Lower bound the pooled rational reference at the actual
retimed box after deleting multiples of the child prime. -/
theorem poolLog (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N in atTop, ∀ (M V P q : ℕ), q.Prime → 32 ≤ M → 0<V →
    workScale N ≤ log (M:ℝ) → log (M:ℝ) ≤ (5/4:ℝ)*workScale N →
    workScale N/300 ≤ log (V:ℝ) → log (V:ℝ) ≤ (9/20:ℝ)*workScale N →
    (∀p∈sourcePrimes P, log (p:ℝ) ≤ (5/9:ℝ)*workScale N ∧
      workScale N/5000 ≤ 2*log (V:ℝ)-log (p:ℝ)) →
    (3/100:ℝ)*H N ≤ log (q:ℝ) → rationalCutoff N ≤ P → 2*P ≤ M →
    let y := rationalCutoff N
    0 < sourceReference q y M V P ∧
    2*log (V:ℝ)-log (q:ℝ)-6*H N ≤ log (sourceReference q y M V P) := by
  obtain ⟨T,primeCount⟩ := eventually_atTop.mp (PhysicalParentBand.population rh grh)
  filter_upwards [Wave3GMainEarlyPopulation.referencePrice rh,tag_half rh,mainRanges,
    IntegerInputScales.geometry,timeTop.eventually_ge_atTop (max 64 (log ((T+1:ℕ):ℝ)+1)),
    scaleTop.eventually_ge_atTop 4096] with N ref half main geo Hbig root
  intro M V P q qp M32 vp mL mH vL vH tag qL yP MP y
  have Tle : T ≤ P := by
    have Ylo : 1000*H N ≤ log (y:ℝ) := main.2.2.2.2.2.2.1
    have Yp : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have Tp : 0<((T+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h := (le_max_right _ _).trans Hbig
    have l : ((T+1:ℕ):ℝ) ≤ (y:ℝ) :=
      (log_le_log_iff Tp Yp).mp (by linarith only [Ylo,h,(le_max_left _ _).trans Hbig])
    exact (Nat.le_succ _).trans ((Nat.cast_le.mp l).trans yP)
  have Hl := (le_max_left _ _).trans Hbig
  have H0 : 0<H N := by linarith only [Hl]
  have Wp : 0<workScale N := mul_pos (zero_lt_one.trans_le (one_le_rpow geo.1 (by norm_num))) H0
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp.pos
  have mp : 0<M := (by decide : 0<32).trans_le M32
  have vp' : 0<(V:ℝ) := Nat.cast_pos.mpr vp
  have p0 : 0<(P:ℝ) := Nat.cast_pos.mpr ((Nat.pow_pos (by decide) : 0<rationalCutoff N).trans_le yP)
  have p1 : 1 ≤ (P:ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp p0)
  have lp : 0<log (2*(P:ℝ)) := log_pos (by linarith only [p1])
  let E := exp (-(4*H N))
  let F := ((V:ℝ)^2/(2*(P:ℝ)))*E/2
  have F0 : 0 ≤ F := div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) p0.le))
    (exp_pos _).le) (by norm_num)
  have each (p : ℕ) (hp : p∈sourcePrimes P) : F ≤ 
      ((tagNumerators q y M V p).card:ℝ)*(FifthOwnRationalPopulation.dens V).card/(M:ℝ) := by
    have ppos : 0<(p:ℝ) := Nat.cast_pos.mpr (sourcePrimeData hp).1.pos
    have h := ref M V p vp (sourcePrimeData hp).1 mL mH vL vH (tag p hp).1 (tag p hp).2
    have e : ((V:ℝ)^2/p)*E ≤ reference y M V p := h
    have upper : (p:ℝ) ≤ 2*(P:ℝ) := by exact_mod_cast (sourcePrimeData hp).2.2
    have Epos : 0<E := exp_pos _
    have front : F ≤ ((V:ℝ)^2/p)*E/2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg (V:ℝ)) ppos upper) Epos.le)
      (by norm_num : (0:ℝ) ≤ 2)
    have b := (front.trans (div_le_div_of_nonneg_right e (by norm_num : (0:ℝ) ≤ 2)))
    have hhalf := half M V p q vp (sourcePrimeData hp).1 qp mL mH vL vH (tag p hp).1 (tag p hp).2 qL
    have lift := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg ((FifthOwnRationalPopulation.dens V).card)))
      (Nat.cast_nonneg M)
    have eq : reference y M V p/2=((nums y M V p).card:ℝ)/2*(FifthOwnRationalPopulation.dens V).card/(M:ℝ) := by
      unfold reference
      ring
    exact b.trans (eq.le.trans lift)
  have total : ((sourcePrimes P).card:ℝ)*F ≤ (q:ℝ)*sourceReference q y M V P := by
    rw [poolByTag qp.pos mp yP,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum each
  have a := primeCount P Tle 1 (by decide) (by rw [Nat.cast_one,log_one]; positivity)
  have b : PhysicalParentBand.parents P 1=sourcePrimes P := by
    ext p; simp [PhysicalParentBand.parents,sourcePrimes,PrimeCharacteristic.primes]
  rw [b,Nat.cast_mul,Nat.cast_ofNat] at a
  have pay := (mul_le_mul_of_nonneg_right a F0).trans total
  have pp : 0<32*(q:ℝ)*log (2*(P:ℝ)) := mul_pos (mul_pos (by norm_num) q0) lp
  let L := (V:ℝ)^2*E/(32*(q:ℝ)*log (2*(P:ℝ)))
  have lp' : 0<L := div_pos (mul_pos (sq_pos_of_pos vp') (exp_pos _)) pp
  have cond : L  ≤  sourceReference q y M V P := by
    apply (mul_le_mul_iff_left₀ q0).mp
    have a : L*(q:ℝ)=(P:ℝ)/(8*log (2*(P:ℝ)))*F := by
      dsimp only [L,F]
      field_simp [p0.ne',q0.ne',lp.ne']
      ring
    rw [a,mul_comm _ (q:ℝ)]
    exact pay
  have lo := log_le_log lp' cond
  have eL : log L=2*log (V:ℝ)-4*H N-log 32-log (q:ℝ)-log (log (2*(P:ℝ))) := by
    dsimp only [L,E]
    rw [log_div (mul_pos (sq_pos_of_pos vp') (exp_pos _)).ne' pp.ne',
      log_mul (sq_pos_of_pos vp').ne' (exp_pos _).ne',log_exp,log_pow,
      log_mul (mul_pos (by norm_num) q0).ne' lp.ne',log_mul (by norm_num) q0.ne']
    push_cast
    ring
  rw [eL] at lo
  have logP : log (2*(P:ℝ)) ≤ log (M:ℝ) := log_le_log (mul_pos (by norm_num) p0)
    (by exact_mod_cast MP)
  have lN : (5/4:ℝ)*workScale N ≤ log (N:ℝ) := by
    exact (mul_le_mul_of_nonneg_right ((by norm_num : (5/4:ℝ) ≤ 4096).trans root) Wp.le).trans_eq
      (rootIdentity geo.1 geo.2.1)
  have lP : log (log (2*(P:ℝ))) ≤ lam N := log_le_log lp (logP.trans (mH.trans lN))
  have lH : lam N ≤ H N := le_mul_of_one_le_left (zero_le_one.trans geo.2.1) (one_le_rpow geo.1 (by norm_num))
  have l32 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
  exact ⟨lp'.trans_le cond,by linarith only [lo,lP,lH,Hl,l32]⟩



theorem paid_grid (rh : RiemannHypothesis) :
    ∀ᶠ N in atTop, ∀ {q y M V P : ℕ},
    0<q → 32 ≤ M → 32 ≤ V → V^2 ≤ M →
    log (M:ℝ) ≤ (5/4:ℝ)*workScale N → primePrice M ≤ (M:ℝ)/32 →
    exp (workScale N/600) ≤ sourceReference q y M V P →
    MainRoutedPooledCells.paidError q y M V P ≤ (sourceReference q y M V P)^2/(mesh N:ℝ)^2 := by
  have grow := (tendsto_exp_mul_div_rpow_atTop 2 (1/1000) (by norm_num : (0:ℝ)<1/1000)).comp workTop
  filter_upwards [meshRanges,workTop.eventually_ge_atTop 10000,grow.eventually_ge_atTop 32000]
    with N meshInfo wBig grow
  intro q y M V P qp M32 V32 Vfit Mu price floor
  let W := workScale N
  let T := productEnd M V
  let m := sourceReference q y M V P
  let J := (mesh N:ℝ)
  have vp : 0<V := (by decide : 0<32).trans_le V32
  have Tp : 0<T := by
    dsimp only [T,productEnd,numeratorEnd]
    exact Nat.mul_pos (Nat.div_pos ((by decide : 8 ≤ 32).trans (M32.trans
      (Nat.le_mul_of_pos_right _ vp))) (by decide)) vp
  have TM : T ≤ M^2 := calc
    _  ≤  M*V*V := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    _ = M*V^2 := by ring
    _  ≤  _ := by simpa only [pow_two] using Nat.mul_le_mul_left M Vfit
  have Wp : 0<W := by linarith only [wBig]
  have Tl : (T.size:ℝ) ≤ 6*W := by
    have sz := logSize Tp
    have h := log_le_log (Nat.cast_pos.mpr Tp) (show (T:ℝ) ≤ (M:ℝ)^2 by exact_mod_cast TM)
    rw [log_pow,Nat.cast_ofNat] at h
    linarith only [sz,h,Mu,wBig]
  have poly : 4224*log (M:ℝ)*(T.size:ℝ) ≤ 32000*W^2 := by
    have t := mul_le_mul Mu Tl (Nat.cast_nonneg _) (by positivity : 0 ≤ (5/4:ℝ)*W)
    nlinarith only [t,sq_nonneg W]
  have eg : 32000*W^2 ≤ exp (W/1000) := by
    change 32000 ≤ exp ((1/1000:ℝ)*W)/W^(2:ℝ) at grow
    rw [rpow_two] at grow
    have o := (le_div_iff₀ (sq_pos_of_pos Wp)).mp grow
    simpa only [div_eq_mul_inv,one_mul,mul_comm W] using o
  have jp : 0<J := Nat.cast_pos.mpr ((by decide : 0<2).trans_le meshInfo.1)
  have m0 : 0 < m := (exp_pos _).trans_le floor
  have mainPrice : (4224*log (M:ℝ)*(T.size:ℝ))*J^2 ≤ m := by
    have Jlog := meshInfo.2.1
    change log J ≤ W/10000 at Jlog
    have ab : exp (W/1000)*J^2 ≤ exp (W/600) := by
      apply (log_le_log_iff (mul_pos (exp_pos _) (sq_pos_of_pos jp)) (exp_pos _)).mp
      rw [log_mul (exp_pos _).ne' (sq_pos_of_pos jp).ne',log_pow,log_exp,log_exp,Nat.cast_ofNat]
      linarith only [Jlog,Wp]
    exact ((mul_le_mul_of_nonneg_right (poly.trans eg) (sq_nonneg J)).trans ab).trans floor
  have E := MainRoutedRational.finiteResidual rh (q:=q) (y:=y) (M:=M) (V:=V) (P:=P)
    qp M32 price Vfit
  change MainRoutedPooledCells.paidError q y M V P ≤ (4224*log (M:ℝ)*(T.size:ℝ))*m at E
  change _ ≤ m^2/J^2
  apply (le_div_iff₀ (sq_pos_of_pos jp)).mpr
  have e := mul_le_mul_of_nonneg_right E (sq_nonneg J)
  refine e.trans ?_
  calc
    _ = ((4224*log (M:ℝ)*(T.size:ℝ))*J^2)*m := by ring
    _  ≤  _ := (mul_le_mul_of_nonneg_right mainPrice m0.le).trans_eq (by ring)

/-- A positive marked volume pays both the reference floor and
the total squared cell error on the same retimed address law. -/
theorem grid_of_volume (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N in atTop, ∀ {q M V P : ℕ}, q.Prime → 32 ≤ M → 32 ≤ V → V^2 ≤ M →
    workScale N ≤ log (M:ℝ) → log (M:ℝ) ≤ (5/4:ℝ)*workScale N →
    workScale N/300 ≤ log (V:ℝ) → log (V:ℝ) ≤ (9/20:ℝ)*workScale N →
    (∀p∈sourcePrimes P, log (p:ℝ) ≤ (5/9:ℝ)*workScale N ∧
      workScale N/5000 ≤ 2*log (V:ℝ)-log (p:ℝ)) →
    (3/100:ℝ)*H N ≤ log (q:ℝ) → rationalCutoff N ≤ P → 2*P ≤ M →
    workScale N/400 ≤ 2*log (V:ℝ)-log (q:ℝ) →
    let y := rationalCutoff N
    let m := sourceReference q y M V P
    exp (workScale N/600) ≤ m ∧ MainRoutedPooledCells.paidError q y M V P ≤ m^2/(mesh N:ℝ)^2 := by
  filter_upwards [poolLog rh grh,paid_grid rh,Wave3GMainEarlyPopulation.widthMargins,meshRanges,
    scaleTop.eventually_ge_atTop 10000,timeTop.eventually_gt_atTop 0] with N logFloor residue wPrices mesh aBig Hp
  intro q M V P qp M32 V32 Vfit mL mH vL vH tags qL yP MP vol y m
  have vp : 0<V := (by decide : 0<32).trans_le V32
  obtain ⟨mp,pay⟩ := logFloor M V P q qp M32 vp mL mH vL vH tags qL yP MP
  have W := mul_le_mul_of_nonneg_right aBig Hp.le
  change 10000*H N ≤ workScale N at W
  have low : exp (workScale N/600) ≤ m := by
    apply (le_log_iff_exp_le mp).mp
    linarith only [pay,vol,W,Hp]
  have mlog : workScale N/300 ≤ log (M:ℝ) := by
    have W0 : 0 ≤ workScale N := by linarith only [W,Hp]
    linarith only [mL,W0]
  have j1 : (1:ℝ)  ≤ FifthOwnRationalPopulation.mesh N := Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans mesh.1)
  have mprice := (wPrices M M32 mlog).2.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg M)
    (by norm_num : (0:ℝ)<32) (by linarith only [j1]))
  exact ⟨low,residue qp.pos M32 V32 Vfit mH mprice low⟩

end Wave3GMainPooledCells

#print axioms Wave3GMainPooledCells.tag_half

#print axioms Wave3GMainPooledCells.caps

#print axioms Wave3GMainPooledCells.poolLog

#print axioms Wave3GMainPooledCells.paid_grid

#print axioms Wave3GMainPooledCells.grid_of_volume
