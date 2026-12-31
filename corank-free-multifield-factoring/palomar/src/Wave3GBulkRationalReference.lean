/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GRationalNearCells

@[expose] public section

noncomputable section
namespace Wave3GBulkRationalReference

open Real Finset Filter IntegerInputScales AuxiliaryPrintedScales FifthIncoming
open FifthOwnRationalPopulation (tops nums dens timeTop)
open AuxiliaryTaggedPopulation (keptDen)
open scoped Classical Topology
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

theorem numerators {q y M V : ℕ} :
    tagNumerators q y M V 1 = childNumerators q y M V := by
  simp only [tagNumerators,childNumerators,SmoothDenominatorMarginal.numerators,mul_one]

theorem denominators {q V : ℕ} (qp : q.Prime) :
    keptDen V q 1 = childDenominatorsAt q V := by
  ext b
  simp only [keptDen,childDenominatorsAt,mem_erase,mem_filter,FifthOwnRationalPopulation.dens]
  constructor
  · intro hb
    refine ⟨hb.2.2,?_⟩
    have bp := (denominatorData hb.2.2).1
    rcases lt_or_gt_of_ne hb.2.1 with lt|gt
    · exact primeCoprime bp qp lt
    · exact (primeCoprime qp bp gt).symm
  · intro hb
    have b1 : b≠1 := (denominatorData hb.1).1.ne_one
    have bq : b≠q := fun h => qp.ne_one (by simpa only [h,Nat.coprime_self] using hb.2)
    exact ⟨b1,bq,hb.1⟩

/-- Ordinary bulk axes use the actual q-coprime smooth numerators
and prime denominators. The removal of q is small even though q can
be below both the rational smooth alphabet and the width. -/
theorem actual (rh : RiemannHypothesis) {κ W a qLo qHi ε : ℝ}
    (κp : 0<κ) (Wp : 0<W) (ap : 0<a) (qlp : 0<qLo) (qhp : 0<qHi) (ep : 0<ε)
    (room : 1/κ/(3*a)<qLo) :
    ∀ᶠ N : ℕ in atTop,∀q : ℕ,q.Prime →
      alphabet κ qLo N≤q → q≤alphabet κ qHi N →
      let M := height κ N
      let V := alphabet κ W N
      let y := alphabet κ a N
      exp ((2*W-qHi-1/κ/(3*a)-ε)*H N)≤childReference q y M V ∧
        Wave3GRationalNearCells.reference q y M V≤4*childReference q y M V := by
  let l := 1/κ/(3*a)
  let δ := min (ε/8) ((qLo-l)/4)
  have δp : 0<δ := lt_min (by positivity) (by dsimp only [l];linarith only [room])
  have δcap : 8*δ≤ε := by
    have b := min_le_left (ε/8) ((qLo-l)/4)
    dsimp only [δ]
    linarith only [b]
  let t := (qLo+l+δ)/2
  have tlo : l+δ<t := by
    dsimp only [t]
    have b := min_le_right (ε/8) ((qLo-l)/4)
    change δ≤(qLo-l)/4 at b
    linarith only [room,b]
  have thi : t<qLo := by dsimp only [t] at tlo ⊢;linarith only [tlo]
  have qLow := (alphabetScale κ qLo κp qlp).eventually (lt_mem_nhds thi)
  have qHigh := (alphabetScale κ qHi κp qhp).eventually (gt_mem_nhds (lt_add_of_pos_right qHi δp))
  have VLow := (alphabetScale κ W κp Wp).eventually (lt_mem_nhds (by linarith only [δp] : W-δ<W))
  let G := AuxiliaryRationalReference.alphTop κ W κp Wp
  filter_upwards [AuxiliaryRationalNumerators.actual rh κ W κ a κ 1 δ κp Wp κp ap κp zero_lt_one δp,
    qLow,qHigh,VLow,AuxiliaryRationalReference.logDenCost κ W δ κp Wp δp,
    G.eventually_gt_atTop 1,G.eventually (AuxiliaryTaggedPopulation.den rh),
    (AuxiliaryFieldGeometry.heightTop κ κp).eventually_gt_atTop 0,
    timeTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop (log 16/(t-(l+δ)))] with
      N numerator qLower qUpper vLower denomPrice V1 den Mp Hp pay
  intro q prime ql qh M V y
  let z := tops M V 1
  let w := exp (-((l+δ)*H N))
  let A := ((nums y M V 1).card:ℝ)
  let A' := ((childNumerators q y M V).card:ℝ)
  let B := ((dens V).card:ℝ)
  let B' := ((childDenominatorsAt q V).card:ℝ)
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr prime.pos
  have Mp' : 0<(M:ℝ) := Nat.cast_pos.mpr Mp
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (by omega : 0<V)
  have VlogP : 0<log (V:ℝ) := log_pos (Nat.one_lt_cast.mpr V1)
  have w0 : 0≤w := (exp_pos _).le
  obtain ⟨zP,inv⟩ := numerator 1 (by decide) (Nat.pow_pos (by decide))
  have lower : (z:ℝ)*w/8≤A := inv
  have qBig : 16*exp ((l+δ)*H N)≤(q:ℝ) := by
    have base := (lt_div_iff₀ Hp).mp qLower
    have a := (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide) : 0<alphabet κ qLo N))
      (Nat.cast_le.mpr ql)).trans' base.le
    have h := (div_le_iff₀ (sub_pos.mpr tlo)).mp pay
    apply (log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) qp).mp
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
    linarith only [a,h]
  have remove : A≤A'+((z/q:ℕ):ℝ) := by
    have a := AuxiliaryTaggedPopulation.eraseTag q 1 y M V prime
    rw [numerators] at a
    dsimp only [A,A',z]
    exact_mod_cast a
  have cut : ((z/q:ℕ):ℝ)≤(z:ℝ)*w/16 := calc
    _ ≤ (z:ℝ)/q := Nat.cast_div_le
    _ ≤ (z:ℝ)/(16*exp ((l+δ)*H N)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by norm_num) (exp_pos _)) qBig
    _ = _ := by dsimp only [w];rw [exp_neg];ring
  have nLower : (z:ℝ)*w/16≤A' := by linarith only [lower,remove,cut]
  have nearNum : A≤2*A' := by linarith only [remove,cut,nLower]
  have denLower : (V:ℝ)/(32*log (V:ℝ))≤B' := by simpa only [denominators prime] using den q 1
  have Bp : 0<B' := (div_pos Vp (mul_pos (by norm_num) VlogP)).trans_le denLower
  have nearDen : B≤2*B' := by
    have eq : (dens V).erase q=childDenominatorsAt q V := by
      rw [←denominators prime]
      unfold keptDen
      symm
      apply erase_eq_of_notMem
      simp only [mem_erase,FifthOwnRationalPopulation.dens,childDenominators,mem_filter]
      exact fun h => Nat.not_prime_one h.2.2
    have ratio : (dens V).card≤((dens V).erase q).card+1 := by
      by_cases h : q∈dens V
      · rw [card_erase_of_mem h]
        omega
      · rw [erase_eq_of_notMem h]
        omega
    rw [eq] at ratio
    have r : B≤B'+1 := by dsimp only [B,B'];exact_mod_cast ratio
    have b : 1≤B' := Nat.one_le_cast.mpr (Nat.cast_pos.mp Bp)
    linarith only [r,b]
  have volume := AuxiliaryRationalReference.finiteVolume (q:=q) (p:=1) (m:=M) (V:=V) (y:=y) (ρ:=w)
    prime.pos (by decide) Mp V1 w0 zP (by rw [numerators];exact nLower)
    (by rw [denominators prime];exact denLower)
  have refEq : AuxiliaryTaggedPopulation.reference q 1 y M V=childReference q y M V := by
    unfold AuxiliaryTaggedPopulation.reference childReference
    rw [numerators,denominators prime]
  rw [refEq] at volume
  have highQ : log (q:ℝ)≤(qHi+δ)*H N :=
    (log_le_log qp (Nat.cast_le.mpr qh)).trans ((div_lt_iff₀ Hp).mp qUpper).le
  have vLog : (W-δ)*H N≤log (V:ℝ) := ((lt_div_iff₀ Hp).mp vLower).le
  have denPos : 0<8192*log (V:ℝ)*(q:ℝ) := mul_pos (mul_pos (by norm_num) VlogP) qp
  have trade : exp ((2*W-qHi-l-ε)*H N)≤
      (V:ℝ)^2*w/(8192*log (V:ℝ)*(q:ℝ)) := by
    apply (log_le_log_iff (exp_pos _) (div_pos (mul_pos (sq_pos_of_pos Vp) (exp_pos _)) denPos)).mp
    rw [log_exp,log_div (mul_pos (sq_pos_of_pos Vp) (exp_pos _)).ne' denPos.ne',
      log_mul (sq_pos_of_pos Vp).ne' (exp_pos _).ne',log_pow,log_mul (mul_pos (by norm_num) VlogP).ne' qp.ne']
    rw [log_exp]
    norm_num only [Nat.cast_ofNat]
    change log (8192*log (V:ℝ))≤δ*H N at denomPrice
    nlinarith only [mul_le_mul_of_nonneg_right δcap Hp.le,mul_nonneg δp.le Hp.le,vLog,highQ,denomPrice]
  refine ⟨trade.trans (by simpa only [Nat.cast_one,mul_one,mul_assoc,mul_comm (q:ℝ)] using volume),?_⟩

  have pr : A*B≤(2*A')*(2*B') := mul_le_mul nearNum nearDen (Nat.cast_nonneg _) (by positivity)
  change A*B/((M:ℝ)*q)≤4*(A'*B'/((q:ℝ)*M))
  exact (div_le_div_of_nonneg_right pr (by positivity)).trans_eq (by ring)

end Wave3GBulkRationalReference

#print axioms Wave3GBulkRationalReference.actual
