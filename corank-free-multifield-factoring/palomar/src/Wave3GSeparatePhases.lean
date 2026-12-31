/- SPDX-License-Identifier: MIT
Brown's signed rectangle and Gaussian cell estimates, adapted to two independent phase maps.

MIT License

Copyright (c) 2026 Adam Brown

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import GaussianCells
import all GaussianCells

@[expose] public section

noncomputable section
namespace Wave3GSeparatePhases

open Finset FiniteExpectation Real SignedPhases GaussianCells
open scoped Classical BigOperators
set_option maxHeartbeats 2500000

/-- Separate phase maps retain the same energy estimate. Only
each marginal phase distribution is needed for Cauchy–Schwarz. -/
theorem phaseProduct (aL hL KL aR hR KR k : ℕ)
    (kL : 0<KL) (kR : 0<KR) (jp : 0<k)
    (divL : KL∣k) (divR : KR∣k) (copL : hL.Coprime KL) (copR : hR.Coprime KR)
    (A B : ℕ→ℝ) :
    (uniform k jp).mean (fun j => |A (key aL hL KL j)*B (key aR hR KR j)|) ≤
      sqrt ((∑t∈KL.divisors,((KL/t).totient:ℝ)*(A t)^2)/(KL:ℝ))*
      sqrt ((∑t∈KR.divisors,((KR/t).totient:ℝ)*(B t)^2)/(KR:ℝ)) := by
  let p := uniform k jp
  let t₁ := key aL hL KL
  let t₂ := key aR hR KR
  have cs := p.cs (fun j => |A (t₁ j)|) (fun j => |B (t₂ j)|)
  simp only [sq_abs,←abs_mul] at cs
  have l : p.mean (fun j => (A (t₁ j))^2)=
      (∑t∈KL.divisors,((KL/t).totient:ℝ)*(A t)^2)/(KL:ℝ) :=
    (uniformMean _ _ _).trans (phaseMean aL hL KL k kL jp divL copL (fun v => (A v)^2))
  have r : p.mean (fun j => (B (t₂ j))^2)=
      (∑t∈KR.divisors,((KR/t).totient:ℝ)*(B t)^2)/(KR:ℝ) :=
    (uniformMean _ _ _).trans (phaseMean aR hR KR k kR jp divR copR (fun v => (B v)^2))
  rw [l,r] at cs
  exact cs

theorem signedCell (aL hL KL aR hR KR k : ℕ) (kL : 0<KL) (kR : 0<KR) (jp : 0<k)
    (divL : KL∣k) (divR : KR∣k) (copL : hL.Coprime KL) (copR : hR.Coprime KR)
    (x₁ l₁ m₁ x₂ l₂ m₂ : ℕ) (m₁p : 0<m₁) (m₂p : 0<m₂) (wide₁ : 2*m₁≤l₁) (wide₂ : 2*m₂≤l₂)
    (a₁ a₂ : ℕ→ℕ) (f g A B : ℕ→ℝ) (u v M N : ℝ) :
    let t₁ := key aL hL KL
    let t₂ := key aR hR KR
    let X := fun j => ProgressionSieve.progression x₁ l₁ m₁ (a₁ j)
    let Y := fun j => ProgressionSieve.progression x₂ l₂ m₂ (a₂ j)
    let J := range k
    (∀j∈J,|PhasePooling.average (X j) f-A (t₁ j)|≤u ∧ |A (t₁ j)|≤M) →
    (∀j∈J,|PhasePooling.average (Y j) g-B (t₂ j)|≤v ∧ |B (t₂ j)|≤N) →
    |(∑ j∈J,rectangular (X j) (Y j) f g)/(∑j∈J,((X j).card:ℝ)*((Y j).card:ℝ))| ≤
    9*(Real.sqrt ((∑t∈KL.divisors,((KL/t).totient:ℝ)*(A t)^2)/KL)*
       Real.sqrt ((∑t∈KR.divisors,((KR/t).totient:ℝ)*(B t)^2)/KR)+u*N+M*v+u*v) := by
  intro t₁ t₂ X Y J left right
  let w (j) := ((X j).card:ℝ)*((Y j).card:ℝ)
  let W := ∑j∈J,w j
  let s₁ := (l₁:ℝ)/m₁
  let s₂ := (l₂:ℝ)/m₂
  let lo := s₁*s₂/4
  have mpos₁ : 0<(m₁:ℝ) := by exact_mod_cast m₁p
  have mpos₂ : 0<(m₂:ℝ) := by exact_mod_cast m₂p
  have jpos : 0<(k:ℝ) := by exact_mod_cast jp
  have s₁p : 0<s₁ := div_pos (by exact_mod_cast (show 0<l₁ by omega)) mpos₁
  have s₂p : 0<s₂ := div_pos (by exact_mod_cast (show 0<l₂ by omega)) mpos₂
  have lop : 0<lo := div_pos (mul_pos s₁p s₂p) (by norm_num)
  have lb (j) : lo≤w j := by
    have lj := (cardinality x₁ l₁ m₁ (a₁ j) m₁p wide₁).1
    have rj := (cardinality x₂ l₂ m₂ (a₂ j) m₂p wide₂).1
    have bound := mul_le_mul lj rj (show 0≤s₂/2 by positivity) (Nat.cast_nonneg _)
    change s₁/2*(s₂/2)≤w j at bound;dsimp only [lo];linarith only [bound]
  have ub (j) : w j≤9*lo := by
    have lj := (cardinality x₁ l₁ m₁ (a₁ j) m₁p wide₁).2
    have rj := (cardinality x₂ l₂ m₂ (a₂ j) m₂p wide₂).2
    have bound := mul_le_mul lj rj (Nat.cast_nonneg _) (show 0≤3*s₁/2 by positivity)
    change w j≤3*s₁/2*(3*s₂/2) at bound;dsimp only [lo];linarith only [bound]
  have total : (k:ℝ)*lo≤W := by
    have bound := sum_le_sum (s := J) (fun j _ => lb j)
    simpa only [J,W,sum_const,card_range,nsmul_eq_mul] using bound
  have wp : 0<W := (mul_pos jpos lop).trans_le total
  let cost (j) := |A (t₁ j)*B (t₂ j)|+u*N+M*v+u*v
  have phaseBound (j) (hj : j∈J) :
      |rectangular (X j) (Y j) f g|≤(9*lo)*cost j := by
    rw [rectangularAverage,abs_mul,abs_of_nonneg (show 0≤((X j).card:ℝ)*((Y j).card:ℝ) by positivity)]
    have b := productError (left j hj).1 (right j hj).1 (left j hj).2 (right j hj).2
    exact mul_le_mul (ub j) b (abs_nonneg _) (by linarith only [lop])
  have num : |∑j∈J,rectangular (X j) (Y j) f g|≤(9*lo)*(∑j∈J,cost j) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum phaseBound).trans_eq (mul_sum _ _ _).symm)
  have nonneg (j) (hj : j∈J) : 0≤cost j :=
    (abs_nonneg _).trans (productError (left j hj).1 (right j hj).1 (left j hj).2 (right j hj).2)
  have summed := sum_nonneg nonneg
  have ratio : |(∑ j∈J,rectangular (X j) (Y j) f g)/W|≤9*((∑j∈J,cost j)/k) := by
    rw [abs_div,abs_of_pos wp]
    calc
      _ ≤ (9*lo)*(∑j∈J,cost j)/((k:ℝ)*lo) :=
        div_le_div₀ (mul_nonneg (by linarith only [lop]) summed) num (mul_pos jpos lop) total
      _ = _ := by field_simp [lop.ne',jpos.ne']
  apply ratio.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have dist := phaseProduct aL hL KL aR hR KR k kL kR jp divL divR copL copR A B
  let p := uniform k jp
  have apply_const (f : ℕ→ℝ) (C : ℝ) : p.mean (fun j => f j+C)=p.mean f+C := by
    rw [p.mean_add f (fun _ => C),p.mean_const]
  have all : (∑j∈J,cost j)/(k:ℝ)=p.mean (fun j => |A (t₁ j)*B (t₂ j)|)+u*N+M*v+u*v := by
    rw [←uniformMean _ jp]
    change p.mean (fun j => |A (t₁ j)*B (t₂ j)|+u*N+M*v+u*v)=_
    rw [apply_const,apply_const,apply_const]
  rw [all]
  linarith only [dist]

theorem signedGaussianCell (aL hL KL aR hR KR k : ℕ) (kL : 0<KL) (kR : 0<KR) (jp : 0<k)
    (divL : KL∣k) (divR : KR∣k) (copL : hL.Coprime KL) (copR : hR.Coprime KR) (l r : Side) (f g A B : ℕ→ℝ) (u v M N L₁ L₂ : ℝ)
    (ρ τ R δ x₀ y₀ : ℝ) (pr : |ρ|≤1) (tp : 0<τ) (t1 : τ≤1)
    (bx : |x₀|≤R) (by₀ : |y₀|≤R) (Lz : 0≤L₁) :
    let t₁ := SignedPhases.key aL hL KL
    let t₂ := SignedPhases.key aR hR KR
    let p := equalWeight _ (cellInhabited k jp l r)
    let G := fun z : Point => weight ρ τ (l.coordinate z.2.1) (r.coordinate z.2.2)
    let C := 10*R*δ/τ^2
    let ε := 2*(Real.pi*C)
    let V := 9*(Real.sqrt ((∑t∈KL.divisors,((KL/t).totient:ℝ)*(A t)^2)/KL)*
       Real.sqrt ((∑t∈KR.divisors,((KR/t).totient:ℝ)*(B t)^2)/KR)+u*N+M*v+u*v)
    ε<1 →
    (∀j∈range k,|PhasePooling.average (l.points j) f-A (t₁ j)|≤u ∧ |A (t₁ j)|≤M) →
    (∀j∈range k,|PhasePooling.average (r.points j) g-B (t₂ j)|≤v ∧ |B (t₂ j)|≤N) →
    (∀j∈range k,PhasePooling.average (l.points j) (fun i => |f i|)≤L₁) →
    (∀j∈range k,PhasePooling.average (r.points j) (fun i => |g i|)≤L₂) →
    (∀j∈range k,∀n∈l.points j,|l.coordinate n|≤R ∧ |l.coordinate n-x₀|≤δ) →
    (∀j∈range k,∀n∈r.points j,|r.coordinate n|≤R ∧ |r.coordinate n-y₀|≤δ) →
    |p.mean (fun z => G z*(f z.2.1*g z.2.2))/p.mean G|≤(V+ε*(L₁*L₂))/(1-ε) := by
  intro t₁ t₂ p G C ε V small left right lm rm lc rc
  let F := fun z : Point => f z.2.1*g z.2.2
  have signed : |p.mean F|≤V := by
    rw [show p.mean F=_ from cellMean _ _ _ (cellInhabited k jp l r) f g]
    exact signedCell aL hL KL aR hR KR k kL kR jp divL divR copL copR l.start l.length l.step r.start r.length r.step
      l.positive r.positive l.wide r.wide l.phase r.phase f g A B u v M N left right
  have unsigned : p.mean (fun z => |F z|)≤L₁*L₂ := absProduct _ _ _ (cellInhabited k jp l r) f g Lz lm rm
  have close (z) (hz : z∈p.support) : |Q ρ τ (l.coordinate z.2.1) (r.coordinate z.2.2)-Q ρ τ x₀ y₀|≤C := by
    have mem := mem_sigma.mp hz
    obtain ⟨lh,rh⟩ := mem_product.mp mem.2
    obtain ⟨lb,ld⟩ := lc z.1 mem.1 z.2.1 lh
    obtain ⟨rb,rd⟩ := rc z.1 mem.1 z.2.2 rh
    exact oscillation _ _ _ _ _ _ _ _ pr tp t1 lb rb bx by₀ ld rd
  obtain ⟨z,hz⟩ := cellInhabited k jp l r
  have cz := (abs_nonneg _).trans (close z hz)
  have ez : 0≤ε := mul_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le cz)
  have limit : Real.pi*C≤1 := by change 2*(Real.pi*C)<1 at small;linarith only [small]
  apply tiltedMean p F G (g₀ := weight ρ τ x₀ y₀) (Real.exp_pos _) ez small signed unsigned
  exact fun z hz => weightClose (close z hz) limit


end Wave3GSeparatePhases

#print axioms Wave3GSeparatePhases.phaseProduct
#print axioms Wave3GSeparatePhases.signedCell
#print axioms Wave3GSeparatePhases.signedGaussianCell
