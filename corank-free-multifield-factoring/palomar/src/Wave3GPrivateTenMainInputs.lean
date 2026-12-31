/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenDescendants
public import TenScreenSchedule

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenMainInputs

open Filter Real IntegerInputScales FifthOwnRationalPopulation FifthIncoming FifthWindowCase
open AuxiliaryPrintedScales (height heightScale)
open FiniteExpectation OriginalFieldLaw OriginalFiniteCoefficientLaw
open scoped Classical Topology

set_option maxHeartbeats 3100000

abbrev δ : ℝ := TenScreenSchedule.delta_10

def degree (N : ℕ) := ActualFieldDegree.degree δ N

def fieldHeight (N : ℕ) := height δ N

def top (N : ℕ) := FifthWindowCase.topBits N

def base (N : ℕ) (B : ℚ) := (LatePrivateCutoffs.units B N).size-1

def width (N : ℕ) (B : ℚ) (e : ℕ) := 2^boxBits e (base N B)

def sigma (N : ℕ) (B : ℚ) := (width N B (top N))^2*N.size^10

theorem sigma_pos {N : ℕ} (B : ℚ) (large : 64≤N.size) : 0<sigma N B := by
  unfold sigma width
  exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide)))
    (Nat.pow_pos ((by decide : 0<64).trans_le large))

/-- The stock fresh-address dyadic law with the retimed main degree,
height, and top box. Its guard is the same physical field predicate. -/
def law (N : ℕ) (B : ℚ) (large : 64≤N.size) (env : 0<envSize (fieldHeight N)) :
    Law PhysicalRootedLaw.Tape :=
  joint (PhysicalUnmarkedLaw.rational (fieldHeight N) env)
    (fun _ => vectors (sigma N B) N.size (sigma_pos B large) ((by decide : 0<64).trans_le large)
      (degree N))

theorem integrate (N : ℕ) (B : ℚ) (large : 64≤N.size) (env : 0<envSize (fieldHeight N))
    (f : ℕ→ℕ→List (Option ℤ)→ℝ) :
    (law N B large env).mean (fun z => f z.1.1 z.1.2 z.2)=
      originalMean (fieldHeight N) (fun Q r =>
        (vectors (sigma N B) N.size (sigma_pos B large)
          ((by decide : 0<64).trans_le large) (degree N)).mean (f Q r)) :=
  PhysicalUnmarkedLaw.integrate _ _ env f

theorem field_height_scale :
    Tendsto (fun N => log (fieldHeight N:ℝ)/workScale N) atTop (𝓝 (500/409:ℝ)) := by
  have h := heightScale δ (by norm_num [δ,TenScreenSchedule.delta_10])
  simpa [fieldHeight,δ,TenScreenSchedule.delta_10] using h

theorem main_degree_smaller :
    ∀ᶠ N : ℕ in atTop,degree N<ActualFieldDegree.degree Coppersmith.kappa_u N := by
  have target : δ<Coppersmith.kappa_u := by
    have h := Coppersmith.kappa_u_bounds.1
    norm_num [δ,TenScreenSchedule.delta_10]
    linarith only [h]
  have dp : 0<δ := by norm_num [δ,TenScreenSchedule.delta_10]
  filter_upwards [(ActualFieldDegree.scale dp).1.eventually_lt
    (ActualFieldDegree.scale (dp.trans target)).1 target,scaleTop.eventually_gt_atTop 0] with N cmp pos
  exact_mod_cast ((div_lt_div_iff_of_pos_right pos).mp cmp)

end Wave3GPrivateTenMainInputs

#print axioms Wave3GPrivateTenMainInputs.field_height_scale
#print axioms Wave3GPrivateTenMainInputs.main_degree_smaller
