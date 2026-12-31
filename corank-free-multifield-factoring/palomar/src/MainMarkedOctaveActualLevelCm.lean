/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveAggregateCm
public import MainMarkedOctaveLevelCm

@[expose] public section

/-! Specialize the measured octave charge to the checked, computed
post-prefix Main frame and its exact live cofactor cutoff. -/
noncomputable section
namespace MainMarkedOctaveActualLevelCm

open Filter Finset Real IntegerInputScales FifthIncoming
open FifthOwnRationalPopulation (rationalCutoff)
open Wave3GPrivateTenMainInputs (fieldHeight degree law)
open MainRetimedCutRecurrenceCm (base)
open MainRetimedMarkedReserveCm (level)
open MainMarkedOctaveDebitCm (load)
open MainMarkedOctaveFieldCm (scale levelCap)
open FifthIncomingPublic (BaseFamily)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 7300000

theorem paid (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : (9508/10000:ℝ) ≤ B) (bhi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} [Fact q.Prime] (j : ℕ),
      let e := level N B j
      let e' := level N B (j+1)
      let M := fieldHeight N
      n+2=degree N → 6≤j → e'≠base N B → 4≤q →
      LatePrivateCutoffs.units B N < q → q≤2^e' →
      (∀ p : ℕ,p.Prime → p≤rationalCutoff N → ¬p∣N) →
      ∀ {b : Polynomial (ZMod 2)}, Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (big : 64≤N.size) (env : 0<envSize M),
      ∀ bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop,
      let f := fun Q r=>family.form Q r
      let J := Ico e' e
      let mean := fun g : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ =>
        PhysicalRootedLaw.count (law N B big env) (PhysicalRootedLaw.mark (q:=q) f)
          (fun z=>g z.1.1.1 z.1.1.2 z.2 z.1.2)
      let η := (D N)^(-7*IntegerInputScales.B N)
      mean (fun Q r s xs=>if bad Q r s xs then ∑k∈J,load B N e e' (2^k) f Q r s xs else 0)≤
        (J.card:ℝ)*levelCap N q*mean (fun Q r s xs=>if bad Q r s xs then 1 else 0)+
          2*((J.card:ℝ)+1)*sqrt (39*η)*scale N q+
          (J.card:ℝ)*(102*(D N)^(300010:ℝ)*sqrt η*scale N q) := by
  have lb : (9508/10000:ℚ)≤B :=
    (Rat.cast_le (K:=ℝ)).mp (by simpa only [Rat.cast_div,Rat.cast_ofNat] using blo)
  filter_upwards [MainMarkedOctaveAggregateCm.charge rh grh blo,MainMarkedOctaveLevelCm.geometry lb bhi,
    MainMarkedRationalGeometryCm.reached rh blo] with N charge active rationals
  intro n q prime j e e' M deg j6 regular q4 above qcap rough b irr mon bd family big env bad f J mean η
  obtain ⟨link,elo,later,top,first,drop,Ylow,Yhigh,YV,Ehi⟩ := active j j6 regular
  have qBox := qcap.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) drop)
  have qEarly := qBox.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) first)
  have geometry := rationals e q elo top prime.out above qEarly
  let fast := BitPrivateNumberSchedule.high N e
  change e'=MainRetimedMarkedReserveCm.step N B e fast at link
  have paid := charge e fast deg elo later top first q4 above
    (link ▸ qcap) qBox qEarly (link ▸ Ylow) (link ▸ Yhigh) (link ▸ YV) Ehi geometry.vFits rough
    irr mon bd family big env J (by simpa only [J,←link] using (Subset.rfl : Ico e' e⊆Ico e' e)) bad
  simpa only [←link] using paid

end MainMarkedOctaveActualLevelCm

#print axioms MainMarkedOctaveActualLevelCm.paid
