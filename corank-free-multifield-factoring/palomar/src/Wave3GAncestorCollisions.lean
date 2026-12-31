/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorCofactor
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace Wave3GAncestorCollisions

open Finset FieldIncidences Wave3GAncestorCofactor

private theorem boundedDivisor (v w : Point) {A B m : ℕ}
    (vA : v.1≤A ∧ v.2≤A) (wB : w.1≤B ∧ w.2≤B)
    (mPos : 0<m) (dvd : (m:ℤ)∣determinant v w) :
    |determinant v w/(m:ℤ)|≤((A*B/m:ℕ):ℤ) := by
  have p1 : (v.2:ℤ)*w.1≤((A*B:ℕ):ℤ) := by
    exact_mod_cast Nat.mul_le_mul vA.2 wB.1
  have p2 : (v.1:ℤ)*w.2≤((A*B:ℕ):ℤ) := by
    exact_mod_cast Nat.mul_le_mul vA.1 wB.2
  have n1 : 0≤(v.2:ℤ)*w.1 := by positivity
  have n2 : 0≤(v.1:ℤ)*w.2 := by positivity
  have ab : |determinant v w|≤((A*B:ℕ):ℤ) := by
    unfold determinant
    exact abs_le.mpr ⟨by linarith only [p2,n1], by linarith only [p1,n2]⟩
  have h : (determinant v w).natAbs≤A*B := by
    rw [←Nat.cast_le (α:=ℤ),Int.natCast_natAbs]
    exact ab
  have eq := congrArg Int.natAbs (Int.ediv_mul_cancel dvd)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at eq
  have small : (determinant v w/(m:ℤ)).natAbs≤A*B/m :=
    (Nat.le_div_iff_mul_le mPos).mpr (eq.trans_le h)
  rw [←Int.natCast_natAbs]
  exact_mod_cast small

private theorem codeInjective (v : Point) {m : ℕ} (bPos : 0<v.2)
    (prim : v.1.Coprime v.2) {w z : Point}
    (dw : (m:ℤ)∣determinant v w) (dz : (m:ℤ)∣determinant v z)
    (same : (determinant v w/(m:ℤ),w.2/v.2)=(determinant v z/(m:ℤ),z.2/v.2)) :
    w=z := by
  obtain ⟨u,t,bez⟩ := prim.isCoprime
  have dEq : determinant v w=determinant v z := by
    have row : determinant v w/(m:ℤ)=determinant v z/(m:ℤ) := congrArg Prod.fst same
    rw [←Int.ediv_mul_cancel dw,←Int.ediv_mul_cancel dz,row]
  have remEq : w.2/v.2=z.2/v.2 := congrArg Prod.snd same
  have relation : (v.2:ℤ)*((w.1:ℤ)-z.1)=(v.1:ℤ)*((w.2:ℤ)-z.2) := by
    unfold determinant at dEq
    linear_combination dEq
  let k := u*((w.1:ℤ)-z.1)+t*((w.2:ℤ)-z.2)
  have second : (w.2:ℤ)-z.2=(v.2:ℤ)*k := by
    dsimp only [k]
    linear_combination (-(w.2:ℤ)+z.2)*bez-u*relation
  have diff : (w.2:ℤ)-z.2=((w.2%v.2:ℕ):ℤ)-((z.2%v.2:ℕ):ℤ) := by
    have wq : ((w.2%v.2:ℕ):ℤ)+(v.2:ℤ)*((w.2/v.2:ℕ):ℤ)=(w.2:ℤ) := by exact_mod_cast Nat.mod_add_div w.2 v.2
    have zq : ((z.2%v.2:ℕ):ℤ)+(v.2:ℤ)*((z.2/v.2:ℕ):ℤ)=(z.2:ℤ) := by exact_mod_cast Nat.mod_add_div z.2 v.2
    rw [remEq] at wq
    linarith only [wq,zq]
  have wRem : ((w.2%v.2:ℕ):ℤ)<v.2 := by exact_mod_cast Nat.mod_lt w.2 bPos
  have zRem : ((z.2%v.2:ℕ):ℤ)<v.2 := by exact_mod_cast Nat.mod_lt z.2 bPos
  have wk : 0≤((w.2%v.2:ℕ):ℤ) := Int.natCast_nonneg _
  have zk : 0≤((z.2%v.2:ℕ):ℤ) := Int.natCast_nonneg _
  have b0 : 0<(v.2:ℤ) := Nat.cast_pos.mpr bPos
  have kZero : k=0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with lt|gt
    · have s : k≤ -1 := by omega
      have grid := mul_le_mul_of_nonneg_left s b0.le
      nlinarith only [grid,second,diff,wk,zRem]
    · have s : 1≤k := by omega
      have grid := mul_le_mul_of_nonneg_left s b0.le
      nlinarith only [grid,second,diff,wRem,zk]
  rw [kZero,mul_zero,sub_eq_zero] at second
  rw [second,sub_self,mul_zero,mul_eq_zero] at relation
  obtain h|h := relation
  · exact (b0.ne' h).elim
  · exact Prod.ext (by exact_mod_cast sub_eq_zero.mp h) (by exact_mod_cast second)

/-- At most three bounded bulk points can have any given determinant
with the fixed primitive ancestor, since their denominators differ
by multiples of the ancestor denominator. This charges large-factor
collisions in the determinant quotient before rational filtering. -/
theorem boundedCollision (v : Point) (S : Finset Point) {A B m : ℕ}
    (mPos : 0<m) (bPos : 0<v.2) (prim : v.1.Coprime v.2)
    (vA : v.1≤A ∧ v.2≤A) (width : B≤2*v.2)
    (sites : ∀ w∈S, w.1≤B ∧ w.2≤B) :
    (S.filter (fun w => (m:ℤ)∣determinant v w)).card≤3*(2*(A*B/m)+1) := by
  let U := A*B/m
  let J := Finset.Icc (-(U:ℤ)) (U:ℤ) ×ˢ Finset.range 3
  let code w : ℤ×ℕ := (determinant v w/(m:ℤ),w.2/v.2)
  have h := Finset.card_le_card_of_injOn code (s:=S.filter fun w => (m:ℤ)∣determinant v w)
    (t:=J) (by
      intro w hw
      obtain ⟨hm,div⟩ := mem_filter.mp hw
      obtain ⟨h1,h2⟩ := (abs_le.mp (boundedDivisor v w vA (sites w hm) mPos div))
      have quot : w.2/v.2<3 := (Nat.div_lt_iff_lt_mul bPos).mpr (by
        have b := (sites w hm).2.trans width
        omega)
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,mem_range.mpr quot⟩)
    (by
      intro w hw z hz e
      exact codeInjective v bPos prim (mem_filter.mp hw).2 (mem_filter.mp hz).2 e)
  apply h.trans_eq
  dsimp only [J]
  rw [card_product, Int.card_Icc,card_range]
  have eq : ((U:ℤ)+1-(-(U:ℤ))).toNat=2*U+1 := by omega
  rw [eq]
  exact Nat.mul_comm _ _

/-- A dangerous upper-shell prime divisor of the source norm incurs the
product of that prime and the activated parent in the collision count.
The modulus is the square when the two primes coincide. -/
theorem markedCollision (v : Point) (S : Finset Point) {A B q p : ℕ}
    (qPos : 0<q) (pPos : 0<p) (bPos : 0<v.2) (prim : v.1.Coprime v.2)
    (vA : v.1≤A ∧ v.2≤A) (width : B≤2*v.2)
    (sites : ∀ w∈S, w.1≤B ∧ w.2≤B)
    (marks : ∀ w∈S, (q:ℤ)∣determinant v w) :
    (S.filter (fun w => (p:ℤ)∣determinant v w/(q:ℤ))).card≤3*(2*(A*B/(q*p))+1) := by
  apply le_trans _ (boundedCollision v S (Nat.mul_pos qPos pPos) bPos prim vA width sites)
  apply card_le_card
  intro w hw
  obtain ⟨wS,div⟩ := mem_filter.mp hw
  apply mem_filter.mpr
  refine ⟨wS,?_⟩
  obtain ⟨j,hj⟩ := div
  have d := Int.ediv_mul_cancel (marks w wS)
  rw [hj] at d
  exact ⟨j,by push_cast; rw [←d]; ring⟩

/-- A slope interval of radius δ around a fixed primitive point
uses only its actual determinant bins. This also applies when q is
the common activated parent modulus. -/
theorem nearSlope (v : Point) (S : Finset Point) {A B q : ℕ} (δ : ℝ)
    (qPos : 0<q) (bPos : 0<v.2) (prim : v.1.Coprime v.2)
    (vA : v.2≤A) (width : B≤2*v.2) (δ0 : 0≤δ)
    (sites : ∀ w∈S, 0<w.2 ∧ w.2≤B)
    (divides : ∀w∈S,(q:ℤ)∣determinant v w) :
    (S.filter (fun w => |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|≤δ)).card≤
      3*(2*(⌊δ*A*B⌋₊/q)+1) := by
  let C := ⌊δ*A*B⌋₊
  let U := C/q
  let J := Finset.Icc (-(U:ℤ)) (U:ℤ) ×ˢ Finset.range 3
  let code w : ℤ×ℕ := (determinant v w/(q:ℤ),w.2/v.2)
  have count := Finset.card_le_card_of_injOn code
    (s:=S.filter (fun w => |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|≤δ)) (t:=J) (by
    intro w hw
    obtain ⟨mem,close⟩ := mem_filter.mp hw
    have vb : (0:ℝ)<v.2 := Nat.cast_pos.mpr bPos
    have wb : (0:ℝ)<w.2 := Nat.cast_pos.mpr (sites w mem).1
    have eq : ((determinant v w).natAbs:ℝ)=|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| *((v.2:ℝ)*w.2) := by
      rw [Nat.cast_natAbs,Int.cast_abs,←abs_of_pos (mul_pos vb wb),←abs_mul]
      congr 1
      unfold determinant
      push_cast
      field_simp [vb.ne',wb.ne']
    have cap : (determinant v w).natAbs≤C := by
      apply Nat.le_floor
      rw [eq]
      exact (mul_le_mul_of_nonneg_right close (mul_nonneg vb.le wb.le)).trans
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul (Nat.cast_le.mpr vA) (Nat.cast_le.mpr (sites w mem).2) wb.le (Nat.cast_nonneg A))
          δ0).trans_eq (by ring))
    have ex := congrArg Int.natAbs (Int.ediv_mul_cancel (divides w mem))
    rw [Int.natAbs_mul,Int.natAbs_natCast] at ex
    have h : (determinant v w/(q:ℤ)).natAbs≤U :=
      (Nat.le_div_iff_mul_le qPos).mpr (ex.trans_le cap)
    have small : |determinant v w/(q:ℤ)|≤(U:ℤ) := by
      rw [←Int.natCast_natAbs]
      exact_mod_cast h
    have quot : w.2/v.2<3 := (Nat.div_lt_iff_lt_mul bPos).mpr (by
      have b := (sites w mem).2.trans width
      omega)
    exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp small),mem_range.mpr quot⟩)
    (by
      intro w hw z hz e
      exact codeInjective v bPos prim (divides w (mem_filter.mp hw).1) (divides z (mem_filter.mp hz).1) e)
  apply count.trans_eq
  dsimp only [J]
  rw [card_product, Int.card_Icc,card_range]
  have eq : ((U:ℤ)+1-(-(U:ℤ))).toNat=2*U+1 := by omega
  rw [eq]
  exact Nat.mul_comm _ _

/-- Count a forbidden interval around any source slope by choosing
one bulk site in that interval. The denominator bound stays that of
the bulk box, independent of the source denominator. -/
theorem nearArbitrarySlope (S : Finset Point) {V q : ℕ} (c δ : ℝ)
    (qPos : 0<q) (δ0 : 0≤δ)
    (sites : ∀ w∈S,0<w.2 ∧ w.2≤V ∧ V≤2*w.2 ∧ w.1.Coprime w.2)
    (divides : ∀ v∈S,∀ w∈S,(q:ℤ)∣determinant v w) :
    (S.filter (fun w => |(w.1:ℝ)/w.2-c|≤δ)).card≤3*(2*(⌊(2*δ)*V*V⌋₊/q)+1) := by
  let F := S.filter (fun w => |(w.1:ℝ)/w.2-c|≤δ)
  by_cases nep : F.Nonempty
  · obtain ⟨v,hv⟩ := nep
    obtain ⟨vS,vClose⟩ := mem_filter.mp hv
    have data := sites v vS
    have bound := nearSlope v S (2*δ) qPos data.1 data.2.2.2 data.2.1 data.2.2.1
      (mul_nonneg (by norm_num) δ0) (fun w hw => ⟨(sites w hw).1,(sites w hw).2.1⟩)
      (divides v vS)
    apply le_trans _ bound
    apply card_le_card
    intro w hw
    obtain ⟨wS,wClose⟩ := mem_filter.mp hw
    apply mem_filter.mpr
    refine ⟨wS,?_⟩
    have q := abs_sub_le ((w.1:ℝ)/w.2) c ((v.1:ℝ)/v.2)
    rw [abs_sub_comm c] at q
    linarith only [q,wClose,vClose]
  · change F.card≤_
    rw [not_nonempty_iff_eq_empty.mp nep,card_empty]
    exact Nat.zero_le _

end Wave3GAncestorCollisions

#print axioms Wave3GAncestorCollisions.boundedCollision
#print axioms Wave3GAncestorCollisions.markedCollision

#print axioms Wave3GAncestorCollisions.nearSlope

#print axioms Wave3GAncestorCollisions.nearArbitrarySlope
