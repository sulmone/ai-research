/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideSingletonArchiveCm

@[expose] public section

/-! A subexponential bound for the serialized singleton row and its
coefficient allowance from the degree and rational address widths. -/
noncomputable section
namespace WideSetupArchiveWidthRateCm

open Filter BitTape BitXCode BitYBackend
open TreeIO (width)
open WideSetupReplyBoundCm (coefficientRoom room)
open SharedRootDrawCm (noise)
open BitYSetup.Field (allBits formBits)

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3400000

private theorem noise_bits {X : ℕ → Type} : Rate (X:=X) 0 (fun N _ => (noise N).size) := by
  apply ((Rate.bits (X:=X)).add (Rate.c 1)).mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N positive
  intro _
  have one : (1:ℝ)≤N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr positive)
  have lower : (0:ℝ)≤N.size := Nat.cast_nonneg _
  have ceil : ⌈Real.sqrt (N.size:ℝ)⌉₊≤N.size := Nat.ceil_le.mpr
    (Real.sqrt_le_iff.mpr ⟨lower,le_self_pow₀ one (by decide : (2:ℕ)≠0)⟩)
  simpa only [SharedRootDrawCm.noise,AuxiliaryPrintedScales.noise,Nat.size_pow] using Nat.add_le_add_right ceil 1

private theorem allBits_rate {X : ℕ → Type} (n Q r : Cost X)
    (degree : Rate 0 n) (q : Rate 0 (fun N x=>(Q N x).size)) (s : Rate 0 (fun N x=>(r N x).size)) :
    Rate 0 (fun N x=>allBits N (n N x) (Q N x) (r N x) (noise N)) := by
  let c := Rate.c (X:=X)
  have d := degree.add (c 2)
  have argument := (((((q.add s).add d).add (Rate.bits (X:=X))).add d).add (c 2))
  have form : Rate 0 (fun N x=>formBits N (n N x) (Q N x) (r N x)) := by
    simpa only [formBits,BitYDigit.bits,BitYDigit.span,Int.natAbs_natCast] using
      ((((argument.pow (Classical.choose BitYDigit.widths.width)).add q).add s).add (c 4))
  have radius : Rate 0 (fun N (_ : X N)=>(FiniteGaussianCost.radius (noise N) N.size).size) := by
    apply (noise_bits.add ((Rate.bits (X:=X)).pow 10).size).mono
    exact Eventually.of_forall fun N _=>BitYArithmetic.size_mul (noise N) (N.size^10)
  exact form.add radius

theorem rates {X : ℕ → Type} (n Q r : Cost X)
    (degree : Rate 0 n) (q : Rate 0 (fun N x=>(Q N x).size)) (s : Rate 0 (fun N x=>(r N x).size)) :
    Rate 0 (fun N x=>coefficientRoom (Q N x) (r N x) (allBits N (n N x) (Q N x) (r N x) (noise N))) ∧
    Rate 0 (fun N x=>room N (n N x) (Q N x) (r N x)) := by
  let c := Rate.c (X:=X)
  have nBits := Rate.bits (X:=X)
  have original := allBits_rate n Q r degree q s
  have coefficient := (((q.add s).add ((c 3).left original)).add (c 8))
  have head := (((c 4).left nBits).add ((c 4).left q)).add ((c 4).left s)
  have gauss := (degree.add (c 2)).left (((c 4).left original).add (c 8))
  have materialized := (degree.add (c 3)).left (((c 4).left coefficient).add (c 8))
  exact ⟨coefficient,(((head.add gauss).add materialized).add (c (width BitYSetup.Field.fetch))).add (c 100)⟩

theorem archive_rate {X : ℕ → Type} (raw : ∀ N, X N → T) (n Q r : Cost X)
    (degree : Rate 0 n) (q : Rate 0 (fun N x=>(Q N x).size)) (s : Rate 0 (fun N x=>(r N x).size))
    (reached : ∀ᶠ N : ℕ in atTop,∀ x,(LiveSharedPoolCm.entry (raw N x)).length≤room N (n N x) (Q N x) (r N x)) :
    Rate 0 (fun N x=>width (raw N x)) := by
  apply (rates n Q r degree q s).2.mono
  filter_upwards [reached] with N bound
  intro x
  have fit := bound x
  simp only [LiveSharedPoolCm.entry,TreeIO.tape_len,TreeIO.pair_width,TreeIO.nil_width] at fit
  omega


theorem accepted_addresses {N M Q r : ℕ} [NeZero N] {bits rest : List Bool}
    (height : M≤N) (chosen : (FreshAddressTapeCm.reader N M).read bits=some (.row (Q,r),rest)) :
    Q≤N ∧ r≤N := by
  rw [FreshAddressTapeCm.read_eq] at chosen
  have address := BitYSetup.Field.ranks chosen
  exact ⟨address.1.trans height,address.2.trans height⟩

theorem measured {X : ℕ → Type} (raw : ∀ N, X N → T) (n Q r : Cost X)
    (widths : ∀ᶠ N : ℕ in atTop,∀ x,n N x≤N.size ∧ Q N x≤N ∧ r N x≤N ∧
      (LiveSharedPoolCm.entry (raw N x)).length≤room N (n N x) (Q N x) (r N x)) :
    Rate 0 (fun N x=>width (raw N x)) ∧
    Rate 0 (fun N x=>coefficientRoom (Q N x) (r N x) (allBits N (n N x) (Q N x) (r N x) (noise N))) := by
  have degree := (Rate.bits (X:=X)).mono (widths.mono fun N h x=>(h x).1)
  have q := (Rate.bits (X:=X)).mono (widths.mono fun N h x=>Nat.size_le_size (h x).2.1)
  have rWidth := (Rate.bits (X:=X)).mono (widths.mono fun N h x=>Nat.size_le_size (h x).2.2.1)
  exact ⟨archive_rate raw n Q r degree q rWidth (widths.mono fun N h x=>(h x).2.2.2),
    (rates n Q r degree q rWidth).1⟩

end WideSetupArchiveWidthRateCm

#print axioms WideSetupArchiveWidthRateCm.rates
#print axioms WideSetupArchiveWidthRateCm.archive_rate
#print axioms WideSetupArchiveWidthRateCm.measured
