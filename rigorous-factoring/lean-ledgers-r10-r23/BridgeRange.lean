import Cover16
open Ledger Cover
namespace BridgeRange

def size : Q := 9*(103/125)*(391/200-103/125)^2
def cap : Q := 117/20
def finish : Q := 1/(11/5+1/cap)
def worst : Q := 3542102942025912516123106033159101/606353353172746240000000000000000

theorem peak : worst < 5842/1000 ∧ (5842/1000 : Q) < cap ∧ 0 < size ∧ 0 < cap := by decide +kernel

theorem finiteInvariant (z : ℝ) (h₁ : 0 ≤ z) (h₂ : z ≤ finish) :
    ((size:ℝ)*z)^2*(1-z/cap)*(1-(1+1/(cap:ℝ))*z)-size*z^2 ≤ worst := by
  rw [show finish = 585/1387 by decide +kernel] at h₂
  obtain ⟨a,b,_,ha,hb,h⟩ := Cover16.finiteCover1 z (by simpa using h₁) h₂
  change bridgeTest size cap worst a b () = true at h
  simp only [bridgeTest, decide_eq_true_eq] at h
  obtain ⟨apos, ab, nonneg, bound⟩ := h
  have a₀ : 0 ≤ (a:ℝ) := by exact_mod_cast apos
  have cp : 0 < (cap:ℝ) := by exact_mod_cast peak.2.2.2
  have sp : 0 < (size:ℝ) := by exact_mod_cast peak.2.2.1
  have hbr : (1+1/(cap:ℝ))*(b:ℝ) < 1 := by exact_mod_cast nonneg
  have limit : ((size:ℝ)*b)^2*(1-a/cap)*(1-(1+1/(cap:ℝ))*a)-size*a^2 ≤ worst := by
    unfold bridgeBound at bound
    exact_mod_cast bound
  have vz : (1+1/(cap:ℝ))*z < 1 :=
    (mul_le_mul_of_nonneg_left hb (by positivity)).trans_lt hbr
  have vp : 0 ≤ 1-z/(cap:ℝ) := by
    rw [add_mul, one_mul, one_div_mul_eq_div] at vz
    linarith
  have vf : 0 ≤ 1-(1+1/(cap:ℝ))*z := by linarith
  refine le_trans (sub_le_sub ?_ ?_) limit
  · have f₁ : 1-z/(cap:ℝ) ≤ 1-a/cap := by gcongr
    have f₂ : 1-(1+1/(cap:ℝ))*z ≤ 1-(1+1/(cap:ℝ))*a := by gcongr
    have power : ((size:ℝ)*z)^2 ≤ ((size:ℝ)*b)^2 := by gcongr
    exact mul_le_mul (mul_le_mul power f₁ vp (sq_nonneg _)) f₂ vf
      (mul_nonneg (sq_nonneg _) (vp.trans f₁))
  · gcongr

#print axioms peak
#print axioms finiteInvariant
end BridgeRange
