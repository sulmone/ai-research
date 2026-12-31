/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorRationalEnergy
public import FifthChildSlopeGrid
import all FifthChildSlopeGrid

@[expose] public section

noncomputable section
namespace Wave3GMainFloorCloseCells

open Filter Finset Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open FifthChildRationalGrid RationalSampling RationalGridEnergy
open scoped Classical Topology BigOperators

set_option maxRecDepth 17400
set_option maxHeartbeats 7000000

def constant : ℝ := 13*(2*(2097153:ℝ)^2+2)

/-- Averaged near pairs in the actual final marked child box,
paid by its rational cells and its own reference scale. -/
theorem close (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ {q y j M V : ℕ} [Fact q.Prime],
    0 < j → 32 ≤ M → 0 < V → y ≤ 3*M/4 → V ≤ 3*M/4 → q ≤ 3*M/4 → 0 < envSize M →
    let m := childReference q y M V
    let J := (j:ℝ)
    (∀i,((cell (childNumerators q y M V) (vkey j M V) i).card:ℝ) ≤ 4096*(childNumerators q y M V).card/J) →
    (∀k,((cell (childDenominatorsAt q V) (bkey j V) k).card:ℝ) ≤ 128*(childDenominatorsAt q V).card/J) →
    (∀Q∈fieldPrimes M,childAllowance C q M V Q ≤ m/J^2) →
    FifthChildRationalGrid.paidError q y M V ≤ m^2/J^2 →
    markedMean q M (fun Q r s=>((FifthChildSlopeGrid.pairSet j (childBox q y M V Q r s)).card:ℝ)) ≤ constant*m^2/J := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨C,C0,energy⟩ := integratedCells cg
  refine ⟨C,C0,?_⟩
  intro q y j M V prime jp M32 Vp yM vM qM env m J capA capB allow paid
  have Mp : 0 < M := (by decide : 0 < 32).trans_le M32
  have Jp : 0 < J := Nat.cast_pos.mpr jp
  have m0 : 0 ≤ m := by unfold m childReference; positivity
  have Qp : 0 < 3*M/4 := by omega
  have sumEnergy := (normalizedCells Qp env (energy q y j M V jp Mp Vp yM vM qM)).trans paid
  let T := fun Q r s => ∑i∈range j,∑k∈range j,(cellCount q y j M V Q r i k s:ℝ)^2
  let A := 2097153*m/J^2
  let K := 2*(2097153:ℝ)^2*m^2/J^2
  have cap (Q r : ℕ) (hQ : Q∈fieldPrimes M) (s : ZMod q) (i k : ℕ) :
      (cellCount q y j M V Q r i k s:ℝ) ≤ A+cellError C q y j M V Q r i k s := by
    have a := Wave3GMainFloorRationalEnergy.cap_reference (by omega : 4 ≤ M) prime.out jp hQ (capA i) (capB k)
    have b := (allowanceMono C0 (Q:=Q) (q:=q) (j:=j) (M:=M) (V:=V) (i:=i) (k:=k)).trans (allow Q hQ)
    have c := countLe (C:=C) (q:=q) (y:=y) (j:=j) (M:=M) (V:=V) (Q:=Q) (r:=r) (i:=i) (k:=k) s
    refine c.trans ?_
    have h := add_le_add a b
    change FifthChildRationalGrid.cellReference q y j M V Q i k+cellAllowance C q j M V Q i (cell (childDenominatorsAt q V) (bkey j V) k) ≤ 2097152*m/J^2+m/J^2 at h
    have e := add_le_add h (le_rfl : cellError C q y j M V Q r i k s ≤ cellError C q y j M V Q r i k s)
    simpa only [A,show 2097152*m/J^2+m/J^2=2097153*m/J^2 by ring] using e
  have atAddress (Q r : ℕ) (hQ : Q∈fieldPrimes M) (s : ZMod q) :
      T Q r s ≤ K+2*sumErrors C q y j M V Q r s := by
    have f (i k : ℕ) : (cellCount q y j M V Q r i k s:ℝ)^2 ≤ 2*A^2+2*(cellError C q y j M V Q r i k s)^2 := by
      have c := pow_le_pow_left₀ (Nat.cast_nonneg _) (cap Q r hQ s i k) 2
      nlinarith only [c,sq_nonneg (A-cellError C q y j M V Q r i k s)]
    have hs := sum_le_sum (s:=range j) (fun i _ => sum_le_sum (s:=range j) (fun k _=>f i k))
    refine hs.trans_eq ?_
    simp only [sumErrors,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
    dsimp only [A,K,J]
    field_simp [Jp.ne']
  have b := markedMono q M T (fun Q r s=>K+2*sumErrors C q y j M V Q r s)
    (fun Q hQ r hr s hs=>atAddress Q r hQ s)
  rw [markedAdd,markedScale] at b
  have l := markedConst q M env (show 0 ≤ K by positivity)
  have paidT : markedMean q M T ≤ (2*(2097153:ℝ)^2+2)*m^2/J^2 := by
    apply b.trans
    have c := add_le_add l (mul_le_mul_of_nonneg_left sumEnergy (by norm_num : (0:ℝ) ≤ 2))
    exact c.trans_eq (by unfold K; ring)
  have h := markedMono q M
    (fun Q r s=>((FifthChildSlopeGrid.pairSet j (childBox q y M V Q r s)).card:ℝ))
    (fun Q r s=>13*J*T Q r s)
    (fun Q hQ r hr s hs=>FifthChildSlopeGrid.physicalClose (y:=y) jp Vp hQ hr s hs)
  rw [markedScale] at h
  refine h.trans ((mul_le_mul_of_nonneg_left paidT (by positivity)).trans_eq ?_)
  unfold constant
  field_simp [Jp.ne']

end Wave3GMainFloorCloseCells

#print axioms Wave3GMainFloorCloseCells.close
