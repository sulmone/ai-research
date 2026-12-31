/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalIdealWinningFloorCm
public import Wave3GPrivateTenReachedArray64

@[expose] public section

/-! The completed class law used by the 64-row analytic floor is exactly
uniform. Place that floor on the winning plan's shared class, subsequent
class array and the independent public word that supplies its field mask. -/
noncomputable section
namespace CofinalIdealGenusFloorCm

open Filter Real Finset IntegerInputScales FiniteExpectation
open KalaiClassLaw KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open KalaiPhysicalPrivateRow (physicalEventMass physical_array_uniform)
open PrivateVirtualUniform (indicator prob prob_prod prob_equiv)
open ReachedProductMeanDraft (avg)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenReachedErasure (harmonicBudget)
open CofinalIdealWinningFloorCm (Seeded Word)
open scoped Classical BigOperators Topology

set_option maxRecDepth 33000
set_option maxHeartbeats 6300000
set_option synthInstance.maxSize 140000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

/-- No bounded-retry approximation is used in the analytic private-array
law. Each completed array atom has exactly uniform mass. -/
theorem completed_uniform {ι : Type*} [Fintype ι] {k : ℕ} (hK : cap (u*v)≤2^k)
    (test : (ι→Classes u v)→Prop) : physicalEventMass hK test=prob test := by
  unfold physicalEventMass prob
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun t _=>?_)
  rw [physical_array_uniform]
  by_cases h : test t <;> simp [indicator,h]

def uniformWords (fuel : ℕ) : Law (Word fuel) :=
  Law.normalized Finset.univ (fun _=>(1:ℝ)) (fun _ _=>zero_le_one)
    (by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      exact Nat.cast_pos.mpr Fintype.card_pos)

theorem uniformWords_mean (fuel : ℕ) (pay : Word fuel→ℝ) : (uniformWords fuel).mean pay=avg pay := by
  exact Law.uniform_tape (Finset.univ : Finset (Word fuel)) Finset.univ_nonempty pay

/-- The first class and the remaining array are the coordinates of the
same original class product, with the public field word independent. -/
def swap (E : Type) (n fuel : ℕ) : Seeded E n fuel≃Word fuel × (Fin (n+1)→E) :=
  (Equiv.prodAssoc E (Fin n→E) (Word fuel)).symm.trans
    ((Equiv.prodComm (E × (Fin n→E)) (Word fuel)).trans
      (Equiv.prodCongr (Equiv.refl (Word fuel)) (Fin.consEquiv (fun _ : Fin (n+1)=>E))))

def admitted (B ζ : ℚ) {fuel : ℕ} (mask : Word fuel→Mask (u*v))
    (x : Seeded (Classes u v) (raw (u*v) B ζ) fuel) : Prop :=
  Wave3GPrivateTenReachedArray64.hit B ζ (mask x.2.2) (Fin.cons x.1 x.2.1)

theorem admitted_mass (B ζ : ℚ) {fuel : ℕ} (mask : Word fuel→Mask (u*v)) :
    prob (admitted B ζ mask)=(uniformWords fuel).mean
      (fun word=>prob (Wave3GPrivateTenReachedArray64.hit B ζ (mask word))) := by
  let e := swap (Classes u v) (raw (u*v) B ζ) fuel
  have coord := prob_equiv e (fun x=>Wave3GPrivateTenReachedArray64.hit B ζ (mask x.1) x.2)
  change prob (admitted B ζ mask)=_ at coord
  rw [coord,prob_prod (fun (word : Word fuel) (t : Fin (raw (u*v) B ζ+1)→Classes u v)=>
    Wave3GPrivateTenReachedArray64.hit B ζ (mask word) t),uniformWords_mean,avg]

/-- Moving the field sampler after the reached ten-screen prefix keeps
its joint admission mass with the frozen array. The mask uses the same
fresh suffix for every screen outcome at a fixed public setup. -/
theorem chronological_admitted_mass {A : Type*} (B ζ : ℚ) (before fresh : ℕ)
    (screens : (Fin (raw (u*v) B ζ+1)→Classes u v)→FairStoppedSuffix.Reader A)
    (fits : ∀ t,(screens t).depth≤before) (mask : List Bool→Mask (u*v)) :
    prob (fun x : (Fin (raw (u*v) B ζ+1)→Classes u v) × Word (before+fresh)=>
      ∃ rows tail,(screens x.1).read (List.ofFn x.2)=some (rows,tail) ∧
        Wave3GPrivateTenReachedArray64.hit B ζ (mask (tail.take fresh)) x.1)=
      (uniformWords fresh).mean (fun word=>
        prob (Wave3GPrivateTenReachedArray64.hit B ζ (mask (List.ofFn word)))) := by
  rw [CofinalIdealWinningFloorCm.product_after_prefix screens before fresh fits
    (fun t bits=>Wave3GPrivateTenReachedArray64.hit B ζ (mask bits) t)]
  let classes := Fin (raw (u*v) B ζ+1)→Classes u v
  let prodSwap : classes × Word fresh≃Word fresh × classes := Equiv.prodComm _ _
  have switched := prob_equiv prodSwap
    (fun x=>Wave3GPrivateTenReachedArray64.hit B ζ (mask (List.ofFn x.1)) x.2)
  change prob (fun x : classes × Word fresh=>
    Wave3GPrivateTenReachedArray64.hit B ζ (mask (List.ofFn x.2)) x.1)=_ at switched
  rw [switched,prob_prod (fun (word : Word fresh) (t : classes)=>
    Wave3GPrivateTenReachedArray64.hit B ζ (mask (List.ofFn word)) t),uniformWords_mean,avg]

theorem floor_at_slack {N : ℕ} {ζ : ℚ} {slack probAdmit : ℝ}
    (large : 0≤H N) (close : (ζ:ℝ)/32 ≤ slack/2)
    (floor : (1/4:ℝ)*exp (-((ζ:ℝ)/32)*H N) ≤ probAdmit) :
    (1/4:ℝ)*exp (-(slack/2)*H N) ≤ probAdmit := by
  have exponent : exp (-(slack/2)*H N) ≤ exp (-((ζ:ℝ)/32)*H N) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg close) large)
  exact (mul_le_mul_of_nonneg_left exponent (by norm_num)).trans floor

end CofinalIdealGenusFloorCm

#print axioms CofinalIdealGenusFloorCm.completed_uniform
#print axioms CofinalIdealGenusFloorCm.admitted_mass
#print axioms CofinalIdealGenusFloorCm.chronological_admitted_mass
#print axioms CofinalIdealGenusFloorCm.floor_at_slack
