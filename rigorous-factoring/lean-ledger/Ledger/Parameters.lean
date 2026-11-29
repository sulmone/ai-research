import Mathlib.Tactic

namespace Ledger

-- Frozen supplement, lines 2108–2132. All divisions below are rational.
def m : ℕ := 2^44
abbrev Mq : ℚ := (m : ℚ)
def budget : ℚ := 21546302153 / 10^10
def κ : ℚ := 136252231180569 / 10^14
def T : ℚ := 554974245334589 / 10^15
def scalar : ℚ := 707106781186548 / 10^15
def trials : ℚ := 707106781186548 / 10^15
def ξ : ℚ := 1 / 10^16
def τ := scalar + trials
def s : ℚ := 51 / 100
def r : ℚ := 13 / 50
def ratio : ℚ := 3 / 5
def step := T / Mq
def widthRatio : ℚ := 1/2 + 1/(100*Mq)
def f : ℚ := 1 - 1/(2*Mq)
def w (i : ℕ) : ℚ := i * step
def z (i : ℕ) := 3 * κ * w i ^ 2 / 2
def v (i : ℕ) := widthRatio * z i
def x (i : ℕ) := ratio * v i
def H := v m
def I := 2/(9*T^2) + τ*T*(2/3 + 1/(2*Mq) - 1/(6*Mq^2))
def b := budget - ξ - I
def g := (b + (2+2*H)/(3*κ*b) + 3*ξ)/(2*b-κ/3)
def rate := ξ / κ
def interiorMass := 3*τ*step
def lastMass := 3*(I-τ*T)
def mass (i : ℕ) := if i = m then lastMass else interiorMass
def α (i : ℕ) := mass i / κ

-- Integer exponents from lines 138–150, 853–868, 1928 and 1974–1976.
-- Arguments n,d are bit length and the chosen degree. kY is the elliptic scale.
def bitLength (n : ℕ) := n.log2 + 1
def degreeOK (n d : ℕ) : Prop :=
  3 ≤ d ∧ Odd d ∧ κ^3 * n ≤ (d : ℚ)^3 * bitLength n
-- The least admissible odd degree. 2(n+2)+1 supplies a coarse existence witness.
private theorem degreeExists (n : ℕ) : ∃ d, degreeOK n d := by
  let d := 2*(n+2)+1
  have hd : 3 ≤ d := by dsimp [d]; omega
  have hn : (n : ℚ) ≤ d := by exact_mod_cast (show n ≤ d by dsimp [d]; omega)
  have hdq : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have hbit : (1 : ℚ) ≤ bitLength n := by exact_mod_cast (show 1 ≤ bitLength n by
    unfold bitLength; omega)
  refine ⟨d, hd, ⟨n+2, rfl⟩, ?_⟩
  calc
    κ^3 * n ≤ 9*(d : ℚ) := mul_le_mul (by decide +kernel) hn (Nat.cast_nonneg _) (by norm_num)
    _ ≤ (d : ℚ)^3 := by
      have sq : (3:ℚ)^2 ≤ (d : ℚ)^2 := by gcongr
      nlinarith only [mul_nonneg (sub_nonneg.mpr sq) (Nat.cast_nonneg (α := ℚ) d)]
    _ ≤ (d : ℚ)^3 * bitLength n := le_mul_of_one_le_right (by positivity) hbit

noncomputable def degree (n : ℕ) : ℕ := by classical exact Nat.find (degreeExists n)

theorem degree_spec (n : ℕ) : IsLeast {d | degreeOK n d} (degree n) := by
  classical
  exact ⟨Nat.find_spec (degreeExists n), fun _ hd => Nat.find_min' _ hd⟩

def baseExp (n d : ℕ) := ⌈b * (d * bitLength n : ℕ) / κ⌉₊
def upperExp (i n d : ℕ) := ⌊z i * n / d⌋₊
def lowerExp (i n d : ℕ) := ⌈f * upperExp i n d⌉₊
def firstChild (i n d : ℕ) := ⌊x i * n / d⌋₊
-- Given real log₂ M, this is the width exponent; the ledger uses its coefficient vᵢ.
noncomputable def topWidthExp (i : ℕ) (logM : ℝ) := ⌈(v i : ℝ) * logM⌉₊
def nextChild (base excess : ℕ) := base + ⌊r * excess⌋₊
def innerWidth (base excess : ℕ) := ⌈g * base + s * excess⌉₊
def diagonalPower (depth : ℕ) := 6 * (depth+10)^3
def scalarExp (kY : ℕ) := ⌈scalar * kY⌉₊
def trialExp (kY : ℕ) := ⌈trials * kY⌉₊
def sqrtCeil (d : ℕ) := d.sqrt + if d.sqrt ^ 2 = d then 0 else 1
def smallCutoffExp (d base : ℕ) := sqrtCeil d * base
def ellipticScale (y : ℕ) := sqrtCeil (bitLength y * bitLength (bitLength y))

-- Lines 383–393, 1339–1352. The finite epoch guards degenerate input ranges.
def allocation (i n : ℕ) := ⌊z i * α i * (((n-1)/2-2 : ℕ) : ℚ)⌋₊
def tupleCount (i n d : ℕ) := ⌈(allocation i n : ℚ)/upperExp i n d⌉₊
def slots (t : ℕ) := t + ⌈(t : ℚ)/bitLength t⌉₊
def tupleSpan (E L k : ℕ) := 2*(k*E-L+k)/k
-- Lines 345–350 and 2009–2017. Admission and quota each spend ξ.
-- Elliptic recognition already includes its trial surplus in τ, without another ξ.
def quotaExp (loss : ℚ) (n d : ℕ) := ⌈(loss+ξ)*(d*bitLength n : ℕ)/κ⌉₊
def capFactor : ℕ := 16
def fieldSigma (globalWidth n : ℕ) := globalWidth^2*n^10
def fieldHeightExp (n d : ℕ) := 15*d^2*bitLength n/4

end Ledger
