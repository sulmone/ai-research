/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenBoxes
public import MainPrivateSharedDraw
import all MainPrivateSharedDraw

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenMask

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthIncoming
open Wave3GPrivateTenBoxes Wave3GPrivateTenBalanced
open MainRoutedRational (lowEdge)
open KalaiClassLaw MainPrivateSharedDraw
open scoped Classical Topology BigOperators

set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

abbrev Mask (N : ℕ) := Bin N → ℕ → Prop

def usable {N : ℕ} (mask : Mask N) (i : Bin N) : Finset ℕ :=
  UsableSplitSourceBand.usable (3*N) (lowEdge i.2.val) (mask i)

def represented {N : ℕ} (mask : Mask N) : Finset (Reduced N) :=
  univ.filter fun z => ∃ x : Draw (boxes N) (usable mask), z.a=∏ p∈chosen (boxes N) (usable mask) x,p

def numerator (N : ℕ) : ℕ :=
  ∏ j : Fin 10,(2*(boxes N).radius j+1)^((boxes N).quota j)*
    2^((boxes N).quota j*(boxes N).centre j)

def denominator (N : ℕ) (C : Fin 10→ℕ) : ℕ :=
  ∏ j : Fin 10,(2*(boxes N).quota j*(boxes N).radius j+1)*
    (((boxes N).quota j).factorial*(C j)^((boxes N).quota j))

private theorem interval {N : ℕ} {mask : Mask N} {i : Bin N} {p : ℕ}
    (s0 : 0 < i.2.val) (hp : p∈usable mask i) :
    2^(i.2.val-1) < p ∧ p≤2^i.2.val := by
  have h := (sourcePrimeData (mem_filter.mp hp).1).2
  change 2^(i.2.val-1) < p ∧ p≤2*2^(i.2.val-1) at h
  have suc : i.2.val-1+1=i.2.val := by omega
  exact ⟨h.1,by simpa only [←pow_succ',suc] using h.2⟩

private theorem windows_disjoint {N : ℕ} (mask : Mask N)
    (pos : ∀ i : Bin N, 0 < i.2.val) (inj : Function.Injective (fun i : Bin N => i.2.val))
    (i j : Bin N) (different : i≠j) : Disjoint (usable mask i) (usable mask j) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have pi := interval (pos i) hi
  have pj := interval (pos j) hj
  rcases lt_or_gt_of_ne (fun e => different (inj e)) with h|h
  · exact (not_lt_of_ge (pi.2.trans (Nat.pow_le_pow_right (by decide : 0<2)
      (show i.2.val ≤ j.2.val-1 by change i.2.val < j.2.val at h; omega)))) pj.1
  · exact (not_lt_of_ge (pj.2.trans (Nat.pow_le_pow_right (by decide : 0<2)
      (show j.2.val ≤ i.2.val-1 by change j.2.val < i.2.val at h; omega)))) pi.1

theorem finite :
    ∀ᶠ N : ℕ in atTop,∀ [IsDomain (Zsqrtd (disc N))] (mask : Mask N) (C : Fin 10→ℕ),
    (∀ i, (boxes N).quota i.1≤(usable mask i).card) →
    (∀ i, 2^i.2.val≤C i.1*((usable mask i).card+1-(boxes N).quota i.1)) →
    numerator N ≤ denominator N C*(represented mask).card := by
  filter_upwards [cutoffs,eventually_gt_atTop (0:ℕ)] with N ⟨cw,ge,inj⟩ np
  intro dom mask C room price
  have positive (i : Bin N) : 0 < i.2.val := (by decide : 0<4).trans_le (ge i).1
  obtain ⟨S,rep,count⟩ := represented_classes (boxes N) (usable mask) np
    (windows_disjoint mask positive inj) (fun i _ hp => (interval (positive i) hp).2)
    (fun _ _ hp => ⟨(sourcePrimeData (mem_filter.mp hp).1).1,(mem_filter.mp hp).2.1⟩)
    (charge N) cw C room price
  have sub : S⊆represented mask := fun z hz => mem_filter.mpr ⟨mem_univ _,rep z hz⟩
  exact count.trans (Nat.mul_le_mul_left _ (card_le_card sub))

/-- The balanced-mask lower count gives the genuine completed class-draw
mass and the same lower mass for each good fixed-genus private row. -/
theorem physical :
    ∀ᶠ N : ℕ in atTop,∀ [IsDomain (Zsqrtd (disc N))] [Fintype (G N)],
      ∀ {K : ℕ} (np : 0<N) (hK : cap N≤2^K) (mask : Mask N) (C : Fin 10→ℕ), (∀ j, 0<C j) →
      (∀ i, (boxes N).quota i.1≤(usable mask i).card) →
      (∀ i, 2^i.2.val≤C i.1*((usable mask i).card+1-(boxes N).quota i.1)) →
      let lower := (numerator N:ℝ)/((denominator N C:ℝ)*Fintype.card (Reduced N))
      lower≤formMass hK (represented mask) ∧
      1/((MainPrivateSharedClass.torsion (G N)).card:ℝ)≤formMass hK (good np (represented mask)) ∧
      ∀ I∈good np (represented mask),lower≤formMass hK (rows np (represented mask) I) := by
  filter_upwards [finite] with N all
  intro dom CGroup K np hK mask C Cp room price lower
  have count := all mask C room price
  have pos : 0<denominator N C := prod_pos (fun j _ => Nat.mul_pos (Nat.succ_pos _)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Cp j))))
  have den : (0:ℝ)<denominator N C := Nat.cast_pos.mpr pos
  have cls : (0:ℝ)<Fintype.card (Reduced N) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty_reduced np))
  have h : lower≤formMass hK (represented mask) := by
    dsimp only [lower]
    rw [exactMass np,←div_div]
    apply div_le_div_of_nonneg_right _ cls.le
    apply (div_le_iff₀ den).mpr
    rw [mul_comm]
    exact_mod_cast count
  obtain ⟨genus,rows⟩ := joint np hK (represented mask)
  exact ⟨h,genus,fun I hi => h.trans (rows I hi)⟩

end Wave3GPrivateTenMask

#print axioms Wave3GPrivateTenMask.finite
#print axioms Wave3GPrivateTenMask.physical
