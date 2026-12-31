/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedPhysicalLateErasureCm
public import MainMarkedHarmonicCm

@[expose] public section

/-! Sum the reached cofactor erasure debit over the finite entered
child primes of the computed late frame. -/
noncomputable section
namespace MainMarkedLateTotalErasureCm

open Filter Finset Real IntegerInputScales
open FifthIncoming
open FifthIncomingPublic (BaseFamily)
open FifthOwnRationalPopulation (rationalCutoff)
open Wave3GPrivateTenMainInputs (law degree fieldHeight)
open MainRetimedMarkedReserveCm (level)
open MainRetimedCutRecurrenceCm (base)
open MainMarkedPhysicalErasureCm (raw)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 8000000

def children (B : ℚ) (N e' : ℕ) : Finset ℕ :=
  (Ioc (LatePrivateCutoffs.units B N) (2^e')).filter Nat.Prime

abbrev Key (B : ℚ) (N e' : ℕ) := {q : ℕ // q∈children B N e'}

instance keyPrime {B : ℚ} {N e' : ℕ} (q : Key B N e') : Fact q.val.Prime :=
  ⟨(mem_filter.mp q.property).2⟩

theorem paid (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ)≤B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ} (j : ℕ),
      let e := level N B j
      let e' := level N B (j+1)
      let M := fieldHeight N
      n+2=degree N → 6≤j → e'≠base N B →
      (∀ q : Key B N e',4≤q.val ∧ ¬q.val∣N) →
      (∀ p : ℕ,p.Prime → p≤rationalCutoff N → ¬p∣N) →
      ∀ {b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (big : 64≤N.size) (env : 0<envSize M),
      ∀ bad : ∀ q : Key B N e',ℕ→ℕ→ZMod q.val→List (Option ℤ)→Prop,
      let f := fun Q r=>family.form Q r
      let J := Ico e' e
      let P := law N B big env
      let Mbad := fun q : Key B N e' => PhysicalRootedLaw.count P (PhysicalRootedLaw.mark (q:=q.val) f)
        (fun z=>if bad q z.1.1.1 z.1.1.2 z.2 z.1.2 then 1 else 0)
      P.mean (fun z=>∑q : Key B N e',∑s : ZMod q.val,raw B N e e' J f (bad q) z s)≤
        (D N)^(18135:ℝ)*(∑q : Key B N e',Mbad q/q.val)+(D N)^(-3*IntegerInputScales.B N+3) := by
  have lq : (9508/10000:ℚ)≤B :=
    (Rat.cast_le (K:=ℝ)).mp (by simpa only [Rat.cast_div,Rat.cast_ofNat] using lo)
  filter_upwards [MainMarkedPhysicalLateErasureCm.paid rh grh lo hi,MainMarkedOctaveLevelCm.geometry lq hi,
    MainMarkedHarmonicCm.rate,IntegerInputScales.geometry] with N pay levels harmonic geo
  intro n j e e' M deg j6 regular fits rough b irr mon bd family big env bad f J P Mbad
  let T := Key B N e'
  let cap := (D N)^(18135:ℝ)
  let err := (D N)^(-3*IntegerInputScales.B N)
  have err0 : 0≤err := rpow_nonneg (zero_le_one.trans geo.1) _
  have geometric := levels j j6 regular
  have eTop : e'≤FifthWindowCase.topBits N := geometric.2.2.2.2.2.1.trans geometric.2.2.2.1
  have hSum : (∑q : T,(1:ℝ)/q.val)≤(D N)^(3:ℝ) := by
    let S := children B N e'
    have sub : S⊆Icc 1 (2^e') := fun q hq=>mem_Icc.mpr
      ⟨(mem_filter.mp hq).2.pos,(mem_Ioc.mp (mem_filter.mp hq).1).2⟩
    rw [show (univ : Finset T)=S.attach from Finset.univ_eq_attach S, sum_attach S (fun q=>(1:ℝ)/q)]
    exact harmonic e' eTop S sub
  have pair (q : T) :=
    have tag := (mem_Ioc.mp (mem_filter.mp q.property).1)
    pay j deg j6 regular (fits q).1 tag.1 tag.2 (fits q).2 rough irr mon bd family big env (bad q)
  rw [P.mean_sum]
  calc
    _ ≤ ∑q : T,(cap*Mbad q+err)/q.val := sum_le_sum (fun q _=>pair q)
    _ = cap*(∑q : T,Mbad q/q.val)+err*(∑q : T,(1:ℝ)/q.val) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      exact sum_congr rfl (fun _ _=>by ring)
    _ ≤ _ := by
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_left hSum err0).trans_eq
        (by unfold err; rw [←rpow_add (zero_lt_one.trans_le geo.1)])

end MainMarkedLateTotalErasureCm

#print axioms MainMarkedLateTotalErasureCm.paid
