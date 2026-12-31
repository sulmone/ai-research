/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's MainRoutedRational.finiteResidual.
Copyright (c) 2026 Adam Brown.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import MainInternalRationalCells
public import Wave3GMainFloorRational
import all MainInternalRationalCells

@[expose] public section

noncomputable section
namespace Wave3GMainFloorRationalEnergy

open Filter Finset Real IntegerInputScales FifthOwnRationalPopulation FifthIncoming
open FifthChildRationalGrid RationalSampling RationalGridEnergy
open scoped Classical Topology

set_option maxRecDepth 17000
set_option maxHeartbeats 6900000

theorem finiteResidual (rh : RiemannHypothesis) {q y M V : ℕ}
    (q0 : 0<q) (m32 : 32≤M) (mPrice : primePrice M≤(M:ℝ)/32)
    (volume : V^2≤M) :
    FifthChildRationalGrid.paidError q y M V≤
      (4224*log (M:ℝ)*(productEnd M V).size)*childReference q y M V := by
  let Ql := ((3*M/4:ℕ):ℝ)
  let X := (M:ℝ)
  let T := productEnd M V
  let A : ℝ := (childNumerators q y M V).card
  let B : ℝ := (childDenominatorsAt q V).card
  let m := childReference q y M V
  have X1 : 1<X := by dsimp only [X];exact_mod_cast ((by decide : 1<32).trans_le m32)
  have xp := zero_lt_one.trans X1
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr q0
  have lp := log_pos X1
  have e := envLower rh m32 mPrice
  have ql : X/2≤Ql := by
    have r : (M:ℝ)≤2*((3*M/4:ℕ):ℝ) := by exact_mod_cast (show M≤2*(3*M/4) by omega)
    linarith only [r]
  have room : T≤M^2 := by
    dsimp only [T,productEnd,numeratorEnd]
    calc
      _ ≤ M*V*V := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
      _ = M*(V^2) := by ring
      _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_left M volume
  have t : (T:ℝ)≤X^2 := by dsimp only [X]; exact_mod_cast room
  have t0 : 0≤(T:ℝ)+1 := add_nonneg (Nat.cast_nonneg _) (by norm_num)
  have pad : X^2+4*Real.pi*((T:ℝ)+1)≤33*X^2 := by
    have p := mul_le_mul_of_nonneg_right pi_le_four t0
    have x := one_le_pow₀ (n := 2) X1.le
    nlinarith only [p,x,t]
  have product : A*B=m*((q:ℝ)*X) := by
    change A*B=(A*B/((q:ℝ)*X))*((q:ℝ)*X)
    rw [div_mul_cancel₀ _ (mul_pos qp xp).ne']
  have scalar : 0≤(T.size:ℝ)*(A*B) := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have bound := mul_le_mul_of_nonneg_right pad scalar
  have denLo : (X/2)*(X^2/(64*log X))*(q:ℝ)≤Ql*envSize M*(q:ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul ql e (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) lp.le))
      ((div_pos xp (by norm_num)).trans_le ql).le) qp.le
  have day : 0<(X/2)*(X^2/(64*log X))*(q:ℝ) :=
    mul_pos (mul_pos (div_pos xp (by norm_num)) (div_pos (sq_pos_of_pos xp) (mul_pos (by norm_num) lp))) qp
  have priceLo : 0≤33*X^2*((T.size:ℝ)*(A*B)) := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) scalar
  unfold FifthChildRationalGrid.paidError residualPrice
  have rearrange : (T.size:ℝ)*A*B=(T.size:ℝ)*(A*B) := by ring
  change (X^2+4*Real.pi*((T:ℝ)+1))*((T.size:ℝ)*A*B)/(Ql*envSize M*q)≤_
  rw [rearrange]
  apply (div_le_div₀ priceLo bound day denLo).trans_eq
  rw [product]
  change 33*X^2*((T.size:ℝ)*(m*((q:ℝ)*X)))/((X/2)*(X^2/(64*log X))*(q:ℝ))=
    (4224*log X*(T.size:ℝ))*m
  field_simp [qp.ne',xp.ne',lp.ne']
  ring


theorem paid_grid (rh : RiemannHypothesis) :
    ∀ᶠ N in atTop, ∀ {q y M V : ℕ},
    0<q → 32 ≤ M → 32 ≤ V → V^2 ≤ M →
    log (M:ℝ) ≤ (5/4:ℝ)*workScale N → primePrice M ≤ (M:ℝ)/32 →
    exp (H N/2) ≤ childReference q y M V →
    FifthChildRationalGrid.paidError q y M V ≤ (childReference q y M V)^2/(mesh N:ℝ)^2 := by
  have grow := (tendsto_exp_mul_div_rpow_atTop 4 (1/1000) (by norm_num : (0:ℝ)<1/1000)).comp timeTop
  filter_upwards [meshRanges,workTop.eventually_ge_atTop 10000,grow.eventually_ge_atTop 32000,
    MainInternalRationalCells.meshLog (by norm_num : (0:ℝ)<1/1000),geometry]
    with N meshInfo wBig grow Jlog geo
  intro q y M V qp M32 V32 Vfit Mu price floor
  let W := workScale N
  let T := productEnd M V
  let m := childReference q y M V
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
  have Hp : 0<H N := mul_pos (rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _) (zero_lt_one.trans_le geo.2.1)
  have hW : W≤(H N)^2 := by
    have l : rootScale N≤H N := le_mul_of_one_le_right
      (rpow_nonneg (zero_le_one.trans geo.1) _) geo.2.1
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right l Hp.le
  have eg : 32000*W^2≤exp (H N/1000) := by
    change 32000≤exp ((1/1000:ℝ)*H N)/(H N)^(4:ℝ) at grow
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast] at grow
    have o := (le_div_iff₀ (pow_pos Hp 4)).mp grow
    have e : W^2≤(H N)^4 := (pow_le_pow_left₀ Wp.le hW 2).trans_eq (by ring)
    have h := mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤32000)
    rw [show H N/1000=(1/1000:ℝ)*H N by ring]; exact h.trans o
  have jp : 0<J := Nat.cast_pos.mpr ((by decide : 0<2).trans_le meshInfo.1)
  have m0 : 0 < m := (exp_pos _).trans_le floor
  have mainPrice : (4224*log (M:ℝ)*(T.size:ℝ))*J^2 ≤ m := by
    change log J≤(1/1000:ℝ)*H N at Jlog
    have ab : exp (H N/1000)*J^2 ≤ exp (H N/2) := by
      apply (log_le_log_iff (mul_pos (exp_pos _) (sq_pos_of_pos jp)) (exp_pos _)).mp
      rw [log_mul (exp_pos _).ne' (sq_pos_of_pos jp).ne',log_pow,log_exp,log_exp,Nat.cast_ofNat]
      linarith only [Jlog,Hp]
    exact ((mul_le_mul_of_nonneg_right (poly.trans eg) (sq_nonneg J)).trans ab).trans floor
  have E := finiteResidual rh (q:=q) (y:=y) (M:=M) (V:=V)
    qp M32 price Vfit
  change FifthChildRationalGrid.paidError q y M V ≤ (4224*log (M:ℝ)*(T.size:ℝ))*m at E
  change _ ≤ m^2/J^2
  apply (le_div_iff₀ (sq_pos_of_pos jp)).mpr
  have e := mul_le_mul_of_nonneg_right E (sq_nonneg J)
  refine e.trans ?_
  calc
    _ = ((4224*log (M:ℝ)*(T.size:ℝ))*J^2)*m := by ring
    _  ≤  _ := (mul_le_mul_of_nonneg_right mainPrice m0.le).trans_eq (by ring)

theorem cap_reference {q y j M V Q i k : ℕ} (M4 : 4≤M) (qp : q.Prime) (jp : 0<j)
    (hQ : Q∈fieldPrimes M)
    (capA : ((cell (childNumerators q y M V) (vkey j M V) i).card:ℝ)≤4096*(childNumerators q y M V).card/(j:ℝ))
    (capB : ((cell (childDenominatorsAt q V) (bkey j V) k).card:ℝ)≤128*(childDenominatorsAt q V).card/(j:ℝ)) :
    FifthChildRationalGrid.cellReference q y j M V Q i k≤2097152*childReference q y M V/(j:ℝ)^2 := by
  have Qlo := (fieldPrimeData hQ).2.1
  have h : (M:ℝ)≤2*(Q.totient:ℝ) := by rw [Nat.totient_prime (fieldPrimeData hQ).1];exact_mod_cast (show M≤2*(Q-1) by omega)
  have kq : (q:ℝ)≤2*(q.totient:ℝ) := by rw [Nat.totient_prime qp];exact_mod_cast (show q≤2*(q-1) by have := qp.two_le;omega)
  have mP : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have qP : (0:ℝ)<q := Nat.cast_pos.mpr qp.pos
  have qT : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp.pos)
  have QT : 0<(Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (fieldPrimeData hQ).1.pos)
  have prod := mul_le_mul kq h mP.le (show 0≤2*(q.totient:ℝ) by positivity)
  have cap := mul_le_mul capA capB (Nat.cast_nonneg _) (by positivity)
  unfold FifthChildRationalGrid.cellReference OriginalSmoothRationalGrid.reference childReference
  rw [div_div]
  refine (div_le_div_of_nonneg_right cap (mul_nonneg qT.le QT.le)).trans ?_
  have top := div_le_div_of_nonneg_left (show 0≤(4096*(childNumerators q y M V).card/(j:ℝ))*(128*(childDenominatorsAt q V).card/(j:ℝ)) by positivity)
    (show 0<(q:ℝ)*M/4 by positivity) (show (q:ℝ)*M/4≤(q.totient:ℝ)*Q.totient by nlinarith only [prod])
  exact top.trans_eq (by ring)

end Wave3GMainFloorRationalEnergy

#print axioms Wave3GMainFloorRationalEnergy.finiteResidual

#print axioms Wave3GMainFloorRationalEnergy.paid_grid

#print axioms Wave3GMainFloorRationalEnergy.cap_reference
