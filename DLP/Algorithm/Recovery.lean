module

public import DLP.Doubling
public import DLP.Filter

@[expose] public section

/-! The counting and recovery interfaces for Path B. -/

namespace DLP.Algorithm

open Finset

private theorem bisect_congr_prefix (c c' : ℕ → ℕ) (L : ℕ)
    (he : ∀ m ≤ L, c m = c' m) :
    ∀ fuel lo hi, lo ≤ L → hi ≤ L → bisectQ c fuel lo hi = bisectQ c' fuel lo hi := by
  intro fuel
  induction fuel with
  | zero => intro lo hi _ _; simp [bisectQ]
  | succ fuel ih =>
    intro lo hi hlo hhi
    have hm : (lo + hi) / 2 ≤ L := by omega
    simp only [bisectQ, he _ hm]
    split
    · rfl
    · split
      · rw [ih _ _ hlo hm]
      · rw [ih _ _ hm hhi]

/-- The member proof only needs the zero prefix counts before the first hit and the
zero-or-one counts within the isolated interval. -/
theorem recover_member_of_isolated {c : ℕ → ℕ} {M x : ℕ} (hM : 1 ≤ M)
    (t : ℕ)
    (hz : ∀ s < t, c (Lseq M s) = 0) (hx : x < Lseq M t)
    (hc : ∀ m ≤ Lseq M t, c m = if x < m then 1 else 0) :
    recover c M = some x := by
  have hK := Nat.le_pow_clog (by decide : 1 < 2) M
  let L := Lseq M t
  have hL : L ≤ M := Lseq_le M hM _
  have ht : t ≤ Nat.clog 2 M := by
    by_contra! hn
    have hs : Lseq M (Nat.clog 2 M) = M :=
      le_antisymm (Lseq_le M hM _) (by simpa [min_eq_left hK] using Lseq_ge M hM (Nat.clog 2 M))
    have h₁ := hz _ hn
    rw [hs] at h₁
    have h₂ : c L ≠ 0 := by rw [hc _ le_rfl, ite_eq_left hx]; decide
    have h₃ : L = M := le_antisymm hL (by
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hn.le
      simpa [min_eq_left (hK.trans hpow)] using Lseq_ge M hM t)
    exact h₂ (h₃.symm ▸ h₁)
  have hd : dbl c M (Nat.clog 2 M + 1) 0 = (t + 1, some L) := by
    simpa using dbl_some c M _ 0 t (Nat.zero_le _) (by omega)
      (fun s _ hs => hz s hs) (by rw [hc _ le_rfl, ite_eq_left hx]; decide)
  let indicator (m : ℕ) : ℕ := if x < m then 1 else 0
  have hm : Monotone indicator := by
    intro i j hij
    dsimp [indicator]
    split_ifs <;> omega
  have hbis := bisect_congr_prefix c indicator L hc (Nat.clog 2 M) 0 L (Nat.zero_le _) le_rfl
  obtain ⟨q, m, hb, _, hm0, hm1, _, hmin⟩ :=
    bisectQ_spec indicator (fun i j hij => hm hij) (Nat.clog 2 M) 0 L
      (by omega) (by simpa using hL.trans hK) (by simp [indicator]) (by simp [indicator, show x < L from hx])
  have he : m = x + 1 := by
    have hx' : x < m := by simpa [indicator] using hm0
    by_contra! hn
    have hh := hmin (x + 1) (by omega) (by omega)
    simp [indicator] at hh
  simp [recover, recoverQ, hd, recoverAux, hbis, hb, he]

section Field

variable {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)} [Fact (Irreducible f)]

/-- The only result required of reduction after unpacking is the zero test.
The result is read in the quotient field at the residue of `X`. -/
noncomputable def intervalSum (a h : AdjoinRoot f) (l u : ℕ) : AdjoinRoot f :=
  ∑ i ∈ Finset.Ico l u, ∑ j ∈ range (ordBound p f), h ^ j * a⁻¹ ^ (i * j)

theorem prefixSum_eq (a h : AdjoinRoot f) (ha : a ≠ 0) (hh : h ≠ 0) (m : ℕ) :
    intervalSum a h 0 m = -((dlpCount (Units.mk0 a ha) (Units.mk0 h hh) m : ℕ) : AdjoinRoot f) := by
  unfold intervalSum dlpCount
  rw [Nat.Ico_zero_eq_range, ordBound_eq, filter_identity a h ha hh]
  congr 2

/-- Recovery from the zero tests of the reduced interval sums. The check on `h = 0`
also covers that input without calling the multiplicative filter. -/
theorem recover_correct (a h : AdjoinRoot f) (ha : a ≠ 0) (c : ℕ → ℕ)
    (hc : h ≠ 0 → ∀ m ≤ ordBound p f, c m = if intervalSum a h 0 m = 0 then 0 else 1) :
    (if h = 0 then none else recover c (ordBound p f)) = dlp ha h := by
  classical
  have hM : 1 ≤ ordBound p f := by
    rw [ordBound_eq]
    have := card_pos (f := f)
    omega
  have hd : orderOf (Units.mk0 a ha) ≤ ordBound p f :=
    Nat.le_of_dvd hM (ordBound_eq (f := f) ▸ orderOf_dvd_ordBound a ha)
  by_cases hh : h = 0
  · rw [ite_eq_left hh, eq_comm, dlp_eq_none_iff, mem_cyclicSub_iff]
    rintro ⟨i, hi⟩
    exact pow_ne_zero i ha (hi.trans hh)
  rw [ite_eq_right hh]
  let A := Units.mk0 a ha
  let H := Units.mk0 h hh
  have hzero (m : ℕ) (hm : m ≤ ordBound p f) :
      c m = if ((dlpCount A H m : ℕ) : AdjoinRoot f) = 0 then 0 else 1 := by
    simp only [hc hh m hm, prefixSum_eq a h ha hh, neg_eq_zero, A, H]
  by_cases hm : h ∈ cyclicSub a
  · obtain ⟨x, hdl, hx, _, hxd⟩ := dlp_spec ha h hm
    have hu : H = A ^ x := Units.ext hx.symm
    obtain ⟨t, hz, hlt, hi⟩ := doubling_isolation A H hu hxd (ordBound p f) hM hd
    have hL := Lseq_le (ordBound p f) hM t
    rw [hdl]
    refine recover_member_of_isolated (x := x) hM t ?_ hlt ?_
    · intro s hs
      rw [hzero _ (Lseq_le _ hM _), hz s hs]
      simp
    · intro m hm
      rw [hzero _ (hm.trans hL), hi m hm]
      split_ifs <;> simp_all
  · rw [(dlp_eq_none_iff ha h).2 hm, recover]
    have hz (m : ℕ) (hm' : m ≤ ordBound p f) : c m = 0 := by
      rw [hzero _ hm']
      have he : (range m).filter (fun i => A ^ i = H) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i _ hi
        exact hm ((mem_cyclicSub_iff h).2 ⟨i, congrArg Units.val hi⟩)
      simp [dlpCount, he]
    have he := dbl_none c (ordBound p f) (Nat.clog 2 (ordBound p f) + 1) 0
      (fun s _ _ => hz _ (Lseq_le _ hM _))
    simp [recoverQ, he, recoverAux]

theorem recover_query_bound (c : ℕ → ℕ) :
    (recoverQ c (ordBound p f)).1 ≤ 2 * bitLength p f + 1 := by
  have hM : 1 ≤ ordBound p f := by
    rw [ordBound_eq]
    have := card_pos (f := f)
    omega
  have hc : Nat.clog 2 (ordBound p f) ≤ bitLength p f :=
    Nat.clog_mono_right 2 (Nat.sub_le _ _)
  have := recoverQ_query_bound c (ordBound p f) hM
  omega

end Field

end DLP.Algorithm
