/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourceLabelDebit
public import Wave3GRationalNearGuard

@[expose] public section

noncomputable section
namespace Wave3GSourceGuardAverage

open Real Finset FifthIncoming FifthChildRationalGrid
open scoped Classical
set_option maxHeartbeats 1800000

/-- Weight a bad rational label only by the source sites in that
label and by their actual same-field marked hit probabilities. -/
theorem debit {q M : ℕ} (qp : 0<q) [NeZero q]
    (P : ℕ→ℕ→Finset FieldIncidences.Point)
    (G : ℕ→ℕ→ZMod q→Prop)
    (cost : ℕ→ℕ→FieldIncidences.Point→ℝ) (K A : ℝ) (A0 : 0≤A)
    (many : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,
      ((P Q r).filter (fun v => (FieldIncidences.slope q v:ZMod q)=s)).card≤K)
    (price : ∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈P Q r,
      cost Q r v≤A*(if admissible q Q r (FieldIncidences.slope q v) ∧ G Q r (FieldIncidences.slope q v) then 1 else 0)) :
    originalMean M (fun Q r => ∑v∈P Q r,cost Q r v)≤
      K*A*(q:ℝ)*markedMean q M (fun Q r s => if G Q r s then 1 else 0) := by
  let V (Q r : ℕ) (s : ZMod q) : ℝ := if admissible q Q r s ∧ G Q r s then 1 else 0
  have row (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) :
      ∑v∈P Q r,cost Q r v≤(K*A)*∑s : ZMod q,V Q r s := by
    rw [←sum_fiberwise (P Q r) (fun (v : FieldIncidences.Point) => (FieldIncidences.slope q v:ZMod q))
      (cost Q r),mul_sum]
    apply sum_le_sum
    intro s _
    have weights :
        ∑v∈(P Q r).filter (fun v => (FieldIncidences.slope q v:ZMod q)=s),cost Q r v≤
        ∑_∈(P Q r).filter (fun v => (FieldIncidences.slope q v:ZMod q)=s),A*V Q r s := by
      apply sum_le_sum
      intro v hv
      obtain ⟨mem,eq⟩ := mem_filter.mp hv
      have z := price Q hQ r hr v mem
      simpa only [eq,V] using z
    rw [sum_const,nsmul_eq_mul] at weights
    have p0 : 0≤V Q r s := by dsimp only [V];split <;> norm_num
    exact weights.trans ((mul_le_mul_of_nonneg_right (many Q hQ r hr s) (mul_nonneg A0 p0)).trans_eq (by ring))
  have bound := originalMono M _ _ row
  rw [originalScale] at bound
  have labels (Q r : ℕ) :
      (∑s : ZMod q,V Q r s) =
      ∑s : ZMod q,if admissible q Q r s then (if G Q r s then 1 else 0) else 0 := by
    apply sum_congr rfl
    intro s _
    by_cases good : admissible q Q r s <;> by_cases miss : G Q r s <;> simp [V,good,miss]
  simp_rw [labels] at bound
  unfold markedMean
  apply bound.trans_eq
  field_simp [show (q:ℝ)≠0 from Nat.cast_ne_zero.mpr qp.ne']

/-- Use the actual p-tagged source multiplicity for each q slope.
The q-root likelihood factor cancels the q in the marked-label mean. -/
theorem tagged {p q M W : ℕ} [Fact q.Prime]
    (pp : p.Prime) (qp : q < p) (pM : p≤3*M/4)
    (P : ℕ→ℕ→Finset FieldIncidences.Point)
    (G : ℕ→ℕ→ZMod q→Prop)
    (cost : ℕ→ℕ→FieldIncidences.Point→ℝ) (U : ℝ) (U0 : 0≤U)
    (sites : ∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈P Q r,
      0<v.2 ∧ v.1.Coprime v.2 ∧ v.1≤W ∧ v.2≤W ∧ W≤2*v.2 ∧ v.2.Coprime q)
    (tag : ∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈P Q r,
      (p:ℤ)∣(r:ℤ)*v.2-(Q:ℤ)*v.1)
    (score : ∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈P Q r,
      cost Q r v≤(U/(q:ℝ))*(if admissible q Q r (FieldIncidences.slope q v) ∧ G Q r (FieldIncidences.slope q v)
        then 1 else 0)) :
    originalMean M (fun Q r => ∑v∈P Q r,cost Q r v)≤
      ((3*(2*(W*W/(p*q))+1):ℕ):ℝ)*U*markedMean q M (fun Q r s => if G Q r s then 1 else 0) := by
  let K := ((3*(2*(W*W/(p*q))+1):ℕ):ℝ)
  have qP : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  apply (debit (Fact.out : q.Prime).pos P G cost K (U/(q:ℝ)) (div_nonneg U0 qP.le) ?_ score).trans_eq
  · field_simp [qP.ne']
    dsimp only [K]
    ring
  intro Q hQ r hr s
  obtain ⟨Qp,Ql,Qu⟩ := fieldPrimeData hQ
  have pQ : IsCoprime (p:ℤ) Q := Int.isCoprime_iff_gcd_eq_one.mpr
    (by exact primeCoprime pp Qp (pM.trans_lt Ql))
  have qMask : IsCoprime (p:ℤ) q := Int.isCoprime_iff_gcd_eq_one.mpr
    (by exact (primeCoprime Fact.out pp qp).symm)
  have b := Wave3GSourceLabelDebit.label_count pp.pos pQ qMask (P Q r) s
    (fun i hi => sites Q hQ r hr i hi) (fun i hi => tag Q hQ r hr i hi)
  have sub : ((P Q r).filter (fun v => (FieldIncidences.slope q v:ZMod q)=s))⊆
      (P Q r).filter (fun v => FieldIncidences.slope q v=s.val) := by
    intro w hw
    obtain ⟨m,h⟩ := mem_filter.mp hw
    have k := congrArg ZMod.val h
    have eq : ((FieldIncidences.slope q w:ZMod q).val)=FieldIncidences.slope q w := by
      unfold FieldIncidences.slope
      rw [ZMod.natCast_zmod_val]
    rw [eq] at k
    exact mem_filter.mpr ⟨m,k⟩
  exact Nat.cast_le.mpr ((card_le_card sub).trans b)

end Wave3GSourceGuardAverage

#print axioms Wave3GSourceGuardAverage.debit
#print axioms Wave3GSourceGuardAverage.tagged
