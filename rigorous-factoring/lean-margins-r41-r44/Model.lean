import Ledger
noncomputable section

namespace Model
open Ledger
-- The normalized polynomial and the factor of x³ in the first timer gain.
def station (c u : ℝ) := (9/4:ℝ)*(5*u + 7*u^2 + 3*u^3) - 3/c^3
def loss (u : ℝ) := (9/4:ℝ)*(u + u^2 + u^3/3)
def gain (c d x : ℝ) := x^3*(1/c^3-loss (d*x^2))
def lastCharge (c y : ℝ) := (3/4+1/c^3)*y^3

private theorem station_strict (c u v : ℝ) (hu : 0 ≤ u) (h : u < v) :
    station c u < station c v := by
  unfold station
  gcongr

private theorem loss_mono (u v : ℝ) (hu : 0 ≤ u) (h : u ≤ v) : loss u ≤ loss v := by
  unfold loss
  gcongr

private theorem positive_factor_bound (x X f F : ℝ) (hx : 0 ≤ x) (hX : x ≤ X)
    (hf : f ≤ F) (hF : 0 ≤ F) : x^3*f ≤ X^3*F :=
  (mul_le_mul_of_nonneg_left hf (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by gcongr) hF)

-- For fixed enlarged room and rate, (121)-(122) would require this to reach one.
def RootBound (c d room ceiling : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → station c (d*x^2) = 0 →
    y+d*y^3 = room → gain c d x + lastCharge c y ≤ ceiling

private theorem last_le (d room y hi : ℝ) (hd : 0 ≤ d) (_hy : 0 ≤ y)
    (hh : 0 ≤ hi) (endSign : room ≤ hi+d*hi^3) (eqn : y+d*y^3 = room) : y ≤ hi := by
  by_contra! h
  have : hi+d*hi^3 < y+d*y^3 := add_lt_add_of_lt_of_le h (by gcongr)
  linarith

theorem direct_bound (c d room ceiling xl xh yh : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hl : 0 ≤ xl) (hh : 0 ≤ xh) (hyh : 0 ≤ yh)
    (leftSign : station c (d*xl^2) ≤ 0) (rightSign : 0 ≤ station c (d*xh^2))
    (lastSign : room ≤ yh+d*yh^3)
    (bound : xh^3/c^3 - xl^3*loss (d*xl^2) + lastCharge c yh ≤ ceiling) :
    RootBound c d room ceiling := by
  intro x y hx hy hxroot hyroot
  have lower : xl ≤ x := by
    by_contra! bad
    have less : d*x^2 < d*xl^2 := by gcongr
    linarith [station_strict c _ _ (by positivity) less]
  have upper : x ≤ xh := by
    by_contra! bad
    have less : d*xh^2 < d*x^2 := by gcongr
    linarith [station_strict c _ _ (by positivity) less]
  have last := last_le d room y yh hd.le hy hyh lastSign hyroot
  have paid : xl^3*loss (d*xl^2) ≤ x^3*loss (d*x^2) := by
    apply mul_le_mul
    · gcongr
    · apply loss_mono <;> first | positivity | gcongr
    · unfold loss; positivity
    · positivity
  have pos : x^3/c^3 ≤ xh^3/c^3 := by gcongr
  have fin : lastCharge c y ≤ lastCharge c yh := by unfold lastCharge; gcongr
  unfold gain
  rw [mul_sub, mul_one_div]
  linarith

theorem universal_bound (c d room ceiling ul uh xh yh : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hl : 0 ≤ ul) (hh : 0 ≤ uh) (hxh : 0 ≤ xh) (hyh : 0 ≤ yh)
    (leftSign : station c ul ≤ 0) (rightSign : 0 ≤ station c uh)
    (peakEnd : uh ≤ d*xh^2) (lastSign : room ≤ yh+d*yh^3)
    (factor : 0 ≤ 1/c^3-loss ul)
    (bound : xh^3*(1/c^3-loss ul) + lastCharge c yh ≤ ceiling) :
    RootBound c d room ceiling := by
  intro x y hx hy hxroot hyroot
  have lower : ul ≤ d*x^2 := by
    by_contra! bad
    linarith [station_strict c _ _ (by positivity) bad]
  have upper : d*x^2 ≤ uh := by
    by_contra! bad
    linarith [station_strict c _ _ hh bad]
  have peak : x ≤ xh := by
    by_contra! bad
    have less : d*xh^2 < d*x^2 := by gcongr
    linarith
  have last := last_le d room y yh hd.le hy hyh lastSign hyroot
  have dec := loss_mono _ _ hl lower
  have pg := positive_factor_bound x xh _ _ hx peak (sub_le_sub_left dec (1/c^3)) factor
  have fin : lastCharge c y ≤ lastCharge c yh := by unfold lastCharge; gcongr
  unfold gain
  linarith

-- Arithmetic parameters for the finite certificate. The area branch uses the
-- maximum on the cell. The second branch uses the enlarged room and size rate.
def product (c lo hi : ℝ) := let v := min hi (max lo (c/2)); v*(c-v)
def CellOK (c s H lo hi : ℝ) : Prop :=
  9*(product c lo hi)^2 ≤ 4*c ∨
    RootBound c (1/((9*product c lo hi-3*s)*c^3)) (c-lo) H
def Covered (c s H l r : ℝ) : Prop :=
  ∀ b : ℝ, l ≤ b → b ≤ r → ∃ lo hi, lo ≤ b ∧ b ≤ hi ∧ CellOK c s H lo hi

theorem single {c s H l r : ℝ} (ok : CellOK c s H l r) : Covered c s H l r :=
  fun _ h₁ h₂ => ⟨l,r,h₁,h₂,ok⟩

theorem join {c s H l m r : ℝ} (a : Covered c s H l m) (b : Covered c s H m r) :
    Covered c s H l r := by
  intro x hx hy
  rcases le_total x m with inLeft | inRight
  · exact a x hx inLeft
  · exact b x inRight hy

theorem product_cast (c l r : Q) : product c l r = (vertexProduct l r c : Q) := by
  unfold product vertexProduct
  push_cast
  rfl

def rateQ (c s lo hi : Q) := 9*vertexProduct lo hi c-3*s
def dQ (c s lo hi : Q) := 1/(rateQ c s lo hi*c^3)
def lossQ (u : Q) := 9/4*(u+u^2+u^3/3)
def lastQ (c y : Q) := (3/4+1/c^3)*y^3
def directQ (c d xl xh yh : Q) := xh^3/c^3-xl^3*lossQ (d*xl^2)+lastQ c yh
def universalQ (c ul xh yh : Q) := xh^3*(1/c^3-lossQ ul)+lastQ c yh

def Direct (c s H lo hi xl xh yl yh : Q) : Prop :=
  let d := dQ c s lo hi
  0 < c ∧ 0 < d ∧ 0 ≤ xl ∧ xl < xh ∧ 0 ≤ yl ∧ yl < yh ∧
  peakSign (d*xl^2) c ≤ 0 ∧ 0 ≤ peakSign (d*xh^2) c ∧
  yl+d*yl^3 ≤ c-lo ∧ c-lo ≤ yh+d*yh^3 ∧ directQ c d xl xh yh ≤ H
instance (c s H lo hi xl xh yl yh : Q) : Decidable (Direct c s H lo hi xl xh yl yh) := by
  unfold Direct; infer_instance

def Universal (c s H lo hi ul uh xl xh yl yh : Q) : Prop :=
  let d := dQ c s lo hi
  0 < c ∧ 0 < d ∧ 0 ≤ ul ∧ ul < uh ∧ 0 ≤ xl ∧ xl < xh ∧ 0 ≤ yl ∧ yl < yh ∧
  peakSign ul c ≤ 0 ∧ 0 ≤ peakSign uh c ∧
  d*xl^2 ≤ uh ∧ uh ≤ d*xh^2 ∧ yl+d*yl^3 ≤ c-lo ∧ c-lo ≤ yh+d*yh^3 ∧
  0 ≤ 1/c^3-lossQ ul ∧ universalQ c ul xh yh ≤ H
instance (c s H lo hi ul uh xl xh yl yh : Q) :
    Decidable (Universal c s H lo hi ul uh xl xh yl yh) := by unfold Universal; infer_instance

theorem area_cell {c s H lo hi : Q} (h : 9*(vertexProduct lo hi c)^2 ≤ 4*c) :
    CellOK c s H lo hi := by
  left
  rw [product_cast]
  exact_mod_cast h

theorem direct_cell {c s H lo hi xl xh yl yh : Q} (h : Direct c s H lo hi xl xh yl yh) :
    CellOK c s H lo hi := by
  obtain ⟨hc, hd, hxl, hx, hyl, hy, h1, h2, _, h3, hb⟩ := h
  right
  rw [product_cast]
  have dc : (1:ℝ)/((9*(vertexProduct lo hi c : Q)-3*(s:ℝ))*(c:ℝ)^3) =
      (dQ c s lo hi : Q) := by unfold dQ rateQ; push_cast; rfl
  rw [dc]
  apply direct_bound _ _ _ _ xl xh yh
  all_goals simp only [station, loss, lastCharge, peakSign, directQ, lossQ, lastQ] at *
  all_goals try rw [show (9/4:ℝ) = ((9/4:ℚ):ℝ) by norm_num]
  all_goals try rw [show (3/4:ℝ) = ((3/4:ℚ):ℝ) by norm_num]
  all_goals first | exact_mod_cast hc | exact_mod_cast hd | exact_mod_cast hxl |
    exact_mod_cast (le_trans hxl hx.le) | exact_mod_cast (le_trans hyl hy.le) |
    exact_mod_cast h1 | exact_mod_cast h2 | exact_mod_cast h3 | exact_mod_cast hb

theorem universal_cell {c s H lo hi ul uh xl xh yl yh : Q}
    (h : Universal c s H lo hi ul uh xl xh yl yh) : CellOK c s H lo hi := by
  obtain ⟨hc, hd, hul, hu, hxl, hx, hyl, hy, h1, h2, _, peak, _, h3, hf, hb⟩ := h
  right
  rw [product_cast]
  have dc : (1:ℝ)/((9*(vertexProduct lo hi c : Q)-3*(s:ℝ))*(c:ℝ)^3) =
      (dQ c s lo hi : Q) := by unfold dQ rateQ; push_cast; rfl
  rw [dc]
  apply universal_bound _ _ _ _ ul uh xh yh
  all_goals simp only [station, loss, lastCharge, peakSign, universalQ, lossQ, lastQ] at *
  all_goals try rw [show (9/4:ℝ) = ((9/4:ℚ):ℝ) by norm_num]
  all_goals try rw [show (3/4:ℝ) = ((3/4:ℚ):ℝ) by norm_num]
  all_goals first | exact_mod_cast hc | exact_mod_cast hd | exact_mod_cast hul |
    exact_mod_cast (le_trans hul hu.le) | exact_mod_cast (le_trans hxl hx.le) |
    exact_mod_cast (le_trans hyl hy.le) | exact_mod_cast h1 | exact_mod_cast h2 |
    exact_mod_cast peak | exact_mod_cast h3 | exact_mod_cast hf | exact_mod_cast hb
-- This is the finite implication used by the model, after equations (120)-(122).
-- Every base passing the strict area test has an enlarged cell with capacity < 1.
def Excludes (c s : ℝ) : Prop :=
  ∀ b : ℝ, 0 ≤ b → b ≤ c → 4*c < 9*(b*(c-b))^2 →
    ∃ lo hi, lo ≤ b ∧ b ≤ hi ∧ c-b ≤ c-lo ∧
      9*b*(c-b)-3*Real.sqrt (2*c) ≤ 9*product c lo hi-3*s ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        let d := 1/((9*product c lo hi-3*s)*c^3)
        station c (d*x^2) = 0 → y+d*y^3 = c-lo → gain c d x + lastCharge c y < 1

theorem excludes_of_cover {c s H : ℝ} (hs : s ≤ Real.sqrt (2*c)) (hH : H < 1)
    (cover : Covered c s H 0 c) : Excludes c s := by
  intro b hb hbc area
  obtain ⟨lo, hi, hl, hr, leaf⟩ := cover b hb hbc
  have hp : b*(c-b) ≤ product c lo hi := by
    unfold product
    simp only [min_def, max_def]
    split_ifs <;> nlinarith [sq_nonneg (b-c/2)]
  have nonneg : 0 ≤ b*(c-b) := mul_nonneg hb (sub_nonneg.mpr hbc)
  rcases leaf with rejected | bound
  · have hsquare : (b*(c-b))^2 ≤ (product c lo hi)^2 := by gcongr
    linarith
  · refine ⟨lo, hi, hl, hr, by linarith, by linarith, ?_⟩
    intro x y hx hy d hxroot hyroot
    exact (bound x y hx hy hxroot hyroot).trans_lt hH

theorem sqrt_lower {c s : Q} (hc : 0 ≤ c) (hs : s^2 ≤ c) : (s:ℝ) ≤ Real.sqrt c := by
  have h₁ : (s:ℝ)^2 ≤ (c:ℝ) := by exact_mod_cast hs
  have h₂ : 0 ≤ (c:ℝ) := by exact_mod_cast hc
  nlinarith [Real.sq_sqrt h₂, Real.sqrt_nonneg (c:ℝ)]

theorem one_cutoff {c s : Q} (hc : 0 < c) (hs : s^2 ≤ c)
    (h : 9*c*(c^2/2-4*s/3)/2 < 1) :
    9*(c:ℝ)*((c:ℝ)^2/2-4*Real.sqrt c/3)/2 < 1 := by
  have low := sqrt_lower hc.le hs
  have hc' : 0 ≤ (c:ℝ) := by exact_mod_cast hc.le
  have upper : 9*(c:ℝ)*((c:ℝ)^2/2-4*(s:ℝ)/3)/2 < 1 := by exact_mod_cast h
  apply lt_of_le_of_lt _ upper
  gcongr

#print axioms station_strict
#print axioms loss_mono
#print axioms positive_factor_bound
#print axioms last_le
#print axioms single
#print axioms product_cast
#print axioms sqrt_lower
#print axioms direct_bound
#print axioms universal_bound
#print axioms join
#print axioms area_cell
#print axioms direct_cell
#print axioms universal_cell
#print axioms excludes_of_cover
#print axioms one_cutoff
end Model
