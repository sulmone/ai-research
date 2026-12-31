/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedSafeReaderIterationCm
public import MainMarkedExactRegularCm
public import MainMarkedOctavePartitionCm

@[expose] public section

/-! The computed marked Main reader has small failure mass on every
initial route, under the exact projection of the settled field setting. -/
noncomputable section
namespace MainMarkedExactReaderIterationCm

open Filter Finset Real IntegerInputScales
open FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (rationalCutoff)
open TenScreenSchedule (A_10 delta_10)
open AuxiliaryPrintedScales (height alphabet)
open Wave3GPrivateTenMainInputs (law degree sigma sigma_pos)
open OriginalFiniteCoefficientLaw (vectors)
open MainRetimedMarkedReserveCm (level plan)
open MainMarkedLateTotalErasureCm (children Key)
open MainMarkedReaderStepCm (readerBad total)
open MainMarkedFloorReaderSeedCm (Matches)
open BitTape.Private.Entry (Setting)
open CantorPointCountFibres (LPPPointCountFibres)
open FastEllipticTargetOnly (TargetTriples)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 9900000

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (lpp : LPPPointCountFibres) {ε : ℝ} (ep : 0 < ε) (models : TargetTriples ε)
    {B : ℚ} (lo : (9508/10000:ℝ)≤B) (floorLo : A_10≤(B:ℝ)) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n k : ℕ},n+2=degree N →
    let M := height delta_10 N
    (∀ p : ℕ,p.Prime → p≤rationalCutoff N → ¬p∣N) →
    (∀ p : ℕ,p.Prime → p≤alphabet delta_10 1000 N → ¬p∣N) →
    ∀ {b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀ (family : BaseFamily N n M b) (big : 64≤N.size) (env : 0 < envSize M)
      (a : PhysicalRootedLaw.Tape→Setting k N),
    let P := law N B big env
    let f := fun Q r=>family.form Q r
    (∀ j q, q∈children B N (level N B (j+1)) → 4≤q ∧ ¬q∣N) →
    (∀ j l, l∈Ico (level N B (j+2)) (level N B (j+1)) →
      ∀ p∈CompleteBandMoment.band (2^l),2 < p ∧ LatePrivateCutoffs.units B N < p) →
    (∀ z∈P.support,Matches f z (a z)) →
    ∀ j≤5,total B P f a N.size.size j≤(D N)^(-(5/2:ℝ)*IntegerInputScales.B N) := by
  have dp : 0 < delta_10 := by norm_num [delta_10]
  filter_upwards [MainMarkedSafeReaderIterationCm.reached rh grh lo floorLo hi,
    MainMarkedExactRegularCm.implies rh grh lpp ep models lo hi,
    (AuxiliaryFieldGeometry.heightTop delta_10 dp).eventually_ge_atTop 16] with N proved gate height
  intro n k deg M rough floorRough b irr mon bd family big env a P f child parent resident
  apply proved deg rough floorRough irr mon bd family big env a child parent resident
  intro h j heightBound e e' kids regular z hz p s prime active range marked fail
  obtain ⟨l,⟨hl,hp⟩,_⟩ := MainMarkedOctavePartitionCm.unique prime active range
  obtain ⟨p2,above⟩ := parent j l hl p hp
  obtain ⟨address,word⟩ := mem_sigma.mp hz
  obtain ⟨hQ,hr⟩ := mem_product.mp address
  obtain ⟨eq,Q,r,xs,form⟩ := resident z hz
  subst n
  change (a z).s.f=f z.1.1 z.1.2 at form
  have geom : MainHybridParityCm.Geometry (a z) :=
    ⟨Q.symm ▸ hQ,r.symm ▸ hr,height⟩
  let _ : Fact p.Prime := ⟨prime⟩
  have native : FifthIncomingPublic.marked (a z).s.Q (a z).s.r (a z).s.f s (a z).s.xs := by
    rw [Q,r,xs,form]
    exact marked
  have words : (a z).s.xs∈(vectors (sigma N B) N.size (sigma_pos B big)
      ((by decide : 0 < 64).trans_le big) ((a z).s.n+2)).support := by
    rw [deg,xs]
    exact word
  have selected : (a z).s.f=family.form (a z).s.Q (a z).s.r := by
    rw [Q,r]
    exact form
  have bad := gate a z h j s deg p2 range active above regular rough geom Q r xs
    irr mon bd family selected big words native fail
  simpa only [Q,r,xs,form] using bad

end MainMarkedExactReaderIterationCm

#print axioms MainMarkedExactReaderIterationCm.reached
