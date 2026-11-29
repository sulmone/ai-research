import Ledger.Grid
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Ledger

-- Each difference is in the units of its source inequality.
-- The line numbers refer to supplement-c2.15463.tex (including inherited formulas).
def meanAfterQuota := (2*g-1)*b-nearJoint-ξ
def probeBits (t : ℕ) := 128*t^3
def tupleExponent : ℕ := 2^52

def margins : List (String × ℚ) := [
  ("2115–2132 | degree lower", κ-1),
  ("1333,2117 | degree upper", 2-κ),
  ("2118–2131 | grid step", step),
  ("2121–2129 | slack", ξ),
  ("1918–1919 | scalar", scalar),
  ("1918–1919 | trial surplus", trials-1/(2*scalar)),
  ("2124 | scaled trial surplus", 2*scalar*trials-1),
  ("1816–1819 | squared price above 2", τ^2-2),
  ("2127–2132 | base exponent", b),
  ("2129 | denominator of g", 2*b-κ/3),
  ("2131–2132 | interior mass", interiorMass),
  ("2131–2132 | terminal mass", lastMass),
  ("853–877 | least private exponent", z 1),
  ("853–877 | least top width", v 1),
  ("1928–1931 | least first cutoff", x 1),
  ("871–876 | sibling separation", f*z 1),
  ("394–400 | 1 minus rational upper bound for log(1/f)", 2-1/f),
  ("871–876 | band span", (1-f)*z 1),
  ("871–881 | parent above width", (f-widthRatio)*z 1),
  ("871–881 | parent above cutoff", (f-ratio*widthRatio)*z 1),
  ("909–913,1284–1285 | own area", (2*widthRatio-1)*z 1),
  ("909–913,1284–1285 | incoming area", (2-ratio)*widthRatio*z 1),
  ("175–181,1940–1941 | width above cutoff", (1-ratio)*widthRatio*z 1),
  ("871–873 | parent below M", 1-z m),
  ("909–913 | child below M", 1-x m),
  ("182–188,2138–2140 | width over base", g-1),
  ("182–188,2138–2140 | width over child slope", s-r),
  ("182–188,2138–2140 | area base coefficient", 2*g-1),
  ("182–188,2138–2140 | area excess coefficient", 2*s-1),
  ("144–156,2138–2140 | positive excess slope", r),
  ("144–156,2138–2140 | child contraction", 1-r),
  ("144–156,2138–2140 | width slope below one", 1-s),
  ("882–887 | internal width cap", H-s*x m),
  ("886–890 | G.57 coefficient height", 15/4-(1+2*H)/κ^3),
  ("886–890 | raw value height", 1/2-H),
  ("886–890,1944–1948 | three-prime conditioning", 2*H-3*x m),
  ("894–902 | G.12 above 1/4", (15-33*x m)/32-1/4),
  ("894–902 | G.17 above 1/10", (15*(1-H)-33*x m)/32-1/10),
  ("912–914 | G.15 variance", (2*g-1)*b-rationalLoss*(1+s*x m)),
  ("202–219 | divided endpoint over far slope", g+(1+2*H)/(b*κ^2)-s/r),
  ("940–945 | G.38 base", (15*(1+2*H+g*b*κ^2)-33)/(32*κ^3)),
  ("940–945 | G.38 excess", 15*s/32),
  ("940–945 | G.32 base", 2*H/κ^3+g*b/κ),
  ("940–945 | G.32 excess", s),
  ("918–929 | near minus far point", nearPoint-farPoint),
  ("918–929 | near minus top point", nearPoint-topPoint),
  ("918–929 | near minus far joint", nearJoint-farJoint),
  ("918–929 | near minus top joint", nearJoint-topJoint),
  ("345–350,927–929 | near point floor", 36*κ/25-nearPoint-ξ),
  ("345–350,927–929 | far point floor", 36*κ/25-farPoint-ξ),
  ("345–350,927–929 | top point floor", 36*κ/25-topPoint-ξ),
  ("345–350,927–929 | near joint floor", 25*κ/12-nearJoint-ξ),
  ("345–350,927–929 | far joint floor", 25*κ/12-farJoint-ξ),
  ("345–350,927–929 | top joint floor", 25*κ/12-topJoint-ξ),
  ("2139–2142 | mean after quota", meanAfterQuota),
  ("2139–2142 | mean rate", rate),
  ("2139–2142 | mean after rate", meanAfterQuota-κ*rate),
  ("2133–2134 | draw below screens", budget-shapeDraws),
  ("2144–2145 | near raw headroom above 10^-13", budget-rawNear-1/10^13),
  ("2215–2217 | first exponent above 2^-91", z 1-1/2^91),
  ("2215–2217 | interior alpha above 2^-46", interiorMass/κ-1/2^46),
  ("2215–2217 | last alpha above 2^-46", lastMass/κ-1/2^46),
  ("1955–1965 | surviving cell before negligible deletions", 3/4-1/16-1/2),
  ("1961–1966 | unmarked yield after loss", 1/4-1/8),
  ("2000–2013 | launch completion surplus", (1/16)*(7/8)-1/32),
  ("2000–2013 | opportunity completion surplus in point-floor units", (1/8)*(7/8)-1/16),
  ("2071–2082,2150–2152 | kernel and first split factors", (1/2)*(7/8)*(1/2)),
  ("1039–1042 | short probe range using log 2 above 1/2", 127/2-20),
  ("1043–1052 | prime count above deletion floor", 1/4-1/10),
  ("523–526,541–545 | multiplier branching headroom", (2:ℚ)^18-(2*2^17-1)),
  ("1652–1661 | long window above Younis exponent", 3/4-7/10),
  ("1671–1683 | contour above strip for epsilon below 1/100", 3/5-(1-(1-1/100)/2)),
  ("1693–1694 | low frequency exponent above required saving", 1/4-2/20-1/8),
  ("1695–1698 | lower horizontal connector saving", 1/4-1/50-1/20),
  ("1703–1712 | mean-square exponent margin", -(2*(3/5-1)+2/50+1/2)-1/5),
  ("1710–1713 | exceptional measure exponent margin", 5/6-4/5),
  ("1773–1781 | limiting affine branch above 1/3", 1/2-1/3),
  ("1918–1928 | exceptional reciprocal exponent", 1-5/6)
]

theorem margins_pos : ∀ p ∈ margins, 0 < p.2 := by
  have h : margins.all (fun p => decide (0 < p.2)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

theorem meanIdentities :
    meanAfterQuota = 2*ξ ∧ meanAfterQuota-κ*rate = ξ := by decide +kernel

-- Lines 394–400. log(1/f) ≤ 1/f - 1, an exact rational upper bound.
theorem bandLog : Real.log ((1/f : ℚ) : ℝ) < 1 := by
  apply (Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1/f : ℚ) : ℝ) by
    exact_mod_cast (show (0 : ℚ) < 1/f by decide +kernel))).trans_lt
  exact_mod_cast (show (1/f : ℚ)-1 < 1 by decide +kernel)

-- The finite exponent checks for the optional tuple illustration never expand 2^(2^52).
theorem tupleScales :
    tupleExponent % 4 = 0 ∧ 64 ≤ tupleExponent ∧
    bitLength (tupleExponent+1)+1 < tupleExponent/4 ∧
    6+91+46 < tupleExponent ∧
    bitLength (12*m) < tupleExponent/2-91-1 ∧ 24*m < tupleExponent/4-46-3 := by
  decide +kernel

-- Lines 1039–1042. For T*≥1, log 2 > 1/2 suffices for the quoted probe range.
theorem probeRange (t : ℕ) (ht : 1 ≤ t) :
    20*(t : ℝ)^3 < ((probeBits t : ℝ)-1)*Real.log 2 := by
  have h : (1:ℝ) ≤ (t : ℝ)^3 := one_le_pow₀ (by exact_mod_cast ht)
  have hlog : (1:ℝ)/2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  unfold probeBits
  push_cast
  nlinarith only [h, hlog, mul_pos (show 0 < 128*(t : ℝ)^3-1 by linarith)
    (sub_pos.mpr hlog)]

-- Lines 144–152, 182–188 and 2138–2140, including an excess of one.
structure RoundedStep (base excess : ℕ) : Prop where
  contracts : nextChild base excess < base + excess
  widthGap : (g-1)*base+(s-r)*excess ≤ (innerWidth base excess : ℚ)-nextChild base excess
  areaGap : (2*g-1)*base+(2*s-1)*excess ≤ 2*(innerWidth base excess : ℚ)-(base+excess : ℕ)

theorem roundedStep (base excess : ℕ) (he : 0 < excess) : RoundedStep base excess := by
  have heq : (0 : ℚ) < excess := by exact_mod_cast he
  have hf := Nat.floor_le (mul_nonneg (show 0 ≤ r by decide +kernel) heq.le)
  have hc := Nat.le_ceil (g*base+s*excess)
  constructor
  · unfold nextChild
    have hlt : ((⌊r*excess⌋₊ : ℕ) : ℚ) < excess :=
      hf.trans_lt (mul_lt_of_lt_one_left heq (by decide +kernel : r < 1))
    exact Nat.add_lt_add_left (by exact_mod_cast hlt) base
  · unfold innerWidth nextChild
    push_cast
    linarith only [hc, hf]
  · unfold innerWidth
    push_cast
    linarith only [hc]

end Ledger
