/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateFullQuotaOversampleCm
public import CofinalChronologicalCleanAdmissionCm
public import Batteries.Tactic.OpenPrivate
import all MainPrivateJointSign

@[expose] public section

/-! Keep the original chronological admission floor while adding the
upper tail on the same private array and the same future Main mask. -/
noncomputable section
namespace CofinalPrivateOversampleAdmissionCm

open Filter Real Finset FiniteExpectation IntegerInputScales
open FifthOwnRationalPopulation (timeTop)
open KalaiClassLaw (Reduced cap)
open KalaiCompositeRow (Classes classEquiv)
open MainPrivateStoppedClassLaw KalaiPhysicalPrivateRow MainPrivateArrayTails
open MainPrivateJointSign
open Wave3GPrivateTenMask (Mask represented)
open Wave3GPrivateTenReachedErasure (scarce)
open Wave3GPrivateTenArray64 (enoughRows visitRoom)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenCenteredPrefix (quotaForms)
open CofinalPrivateFullQuotaOversampleCm (ceiling)
open CofinalIdealWinningFloorCm (Seeded Word)
open CofinalIdealGenusFloorCm (swap uniformWords)
open PrivateVirtualUniform (prob prob_equiv prob_prod)
open private original_good from MainPrivateJointSign
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 9000000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

def bounded (B ζ : ℚ) (I : Classes u v) (words : Fin (raw (u*v) B ζ)→Classes u v) : Prop :=
  MainPrivateQuotaRun.count
    (fun T : Classes u v=>classEquiv.symm (I*T^2)∈quotaForms (u*v) univ) words ≤ ceiling (u*v) B ζ

def hit (B ζ : ℚ) (mask : Mask (u*v)) (t : Fin (raw (u*v) B ζ+1)→Classes u v) : Prop :=
  Wave3GPrivateTenReachedArray64.hit B ζ mask t ∧ bounded B ζ (t 0) (fun i=>t i.succ)

omit [Fact (2<u)] [Fact (2<v)] in
private theorem half {B ζ : ℚ} (bp : (0:ℝ)<B) (zp : (0:ℝ)<ζ) :
    ∀ᶠ N : ℕ in atTop,(1/2:ℝ)≤
      1-(4*exp (-(((B:ℝ)+3*(ζ:ℝ)/16)*H N))+11*exp (-(5*(ζ:ℝ)/32*H N))) := by
  let A : ℝ := (B:ℝ)+3*(ζ:ℝ)/16
  let V : ℝ := 5*(ζ:ℝ)/32
  have ap : 0<A := by dsimp only [A]; positivity
  have vp : 0<V := by dsimp only [V]; positivity
  filter_upwards [timeTop.eventually_ge_atTop (log 16/A),timeTop.eventually_ge_atTop (log 44/V)] with N h r
  have peak : (16:ℝ) ≤ exp (A*H N) :=
    (log_le_iff_le_exp (by norm_num)).mp (((div_le_iff₀ ap).mp h).trans_eq (mul_comm _ _))
  have small : (44:ℝ) ≤ exp (V*H N) :=
    (log_le_iff_le_exp (by norm_num)).mp (((div_le_iff₀ vp).mp r).trans_eq (mul_comm _ _))
  have p := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<16) peak
  have q := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<44) small
  rw [one_div,←exp_neg] at p q
  dsimp only [A,V] at p q
  linarith only [p,q]

omit [Fact (2<u)] [Fact (2<v)] in
theorem physical_floor (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B ζ : ℚ} (bp : (0:ℝ)<B) (zp : (0:ℝ)<ζ) :
    ∀ᶠ N : ℕ in atTop,Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],u*v=N →
        ∀ {k : ℕ} (hK : cap (u*v)≤2^k) (Ω : Type*) (P : Law Ω) (mask : Ω→Mask (u*v)),
        (1/2:ℝ) ≤ P.prob (fun z=>¬scarce (mask z)) →
        (1/4:ℝ)*exp (-((ζ:ℝ)/32*H N)) ≤ P.mean (fun z=>physicalEventMass hK (hit B ζ (mask z))) := by
  let cgrh := Link1AcceptedClosure.production_character_grh grh
  filter_upwards [half bp zp,Wave3GPrivateTenArray64.array rh cgrh bp zp,
    CofinalPrivateFullQuotaOversampleCm.count_tail rh cgrh bp zp] with N enough arrays upper
  intro odd rough u v hu hv product k hK Ω P mask cleanMass
  subst N
  let N := u*v
  let m : ℝ := (1/2)*exp (-((ζ:ℝ)/32*H N))
  have each (z : Ω) (clean : ¬scarce (mask z)) : m ≤ physicalEventMass hK (hit B ζ (mask z)) := by
    let S := represented (mask z)
    have sparse := fun i=>le_of_not_gt (fun bad=>clean ⟨i,bad⟩)
    obtain ⟨genus,low⟩ := arrays odd rough u v rfl hK (mask z) sparse
    let E := fun (I : Classes u v) (t : Fin (raw N B ζ)→Classes u v)=>
      (GoodShared S I ∧ enoughRows B ζ S I t ∧ visitRoom B ζ I t) ∧ bounded B ζ I t
    have conditional (I : Classes u v) (g : GoodShared S I) : (1:ℝ)/2 ≤ physicalEventMass hK (E I) := by
      let A := fun t=>enoughRows B ζ S I t ∧ visitRoom B ζ I t
      let C := bounded (u:=u) (v:=v) B ζ I
      let x := 4*exp (-(((B:ℝ)+3*(ζ:ℝ)/16)*H N))
      let y := exp (-(5*(ζ:ℝ)/32*H N))
      have room : 1-(x+10*y) ≤ physicalEventMass hK A := low I g
      have overflow : physicalEventMass hK (fun t => ¬C t) ≤ y := by
        simpa only [C, bounded, not_le] using upper odd rough u v rfl I k hK
      have bound : physicalEventMass hK (fun t => ¬A t ∨ ¬C t) ≤ (x+10*y)+y := by
        have old : physicalEventMass hK (fun t => ¬A t) ≤ x+10*y := by
          rw [mass_not hK A]
          linarith only [room]
        exact (mass_or hK _ _).trans (add_le_add old overflow)
      have same : (fun t=>¬A t ∨ ¬C t)=(fun t=>¬(A t ∧ C t)) :=
        funext (fun _=>propext (by tauto))
      rw [same,mass_not] at bound
      have paid : (1:ℝ)/2 ≤ physicalEventMass hK (fun t=>A t ∧ C t) := by
        change (1:ℝ)/2≤1-(x+11*y) at enough
        linarith only [bound,enough]
      simpa only [E,A,C,g,true_and] using paid
    have aggregate := original_good hK (GoodShared S) E (1/2) conditional
    exact (mul_le_mul_of_nonneg_left genus (by norm_num : (0:ℝ)≤1/2)).trans aggregate
  have nonnegative : 0 ≤ m := by unfold m; positivity
  have scale : (1/4:ℝ)*exp (-((ζ:ℝ)/32*H N))=(1/2:ℝ)*m := by unfold m; ring
  rw [scale]
  refine (mul_le_mul_of_nonneg_right cleanMass nonnegative).trans ?_
  rw [mul_comm,Law.prob,←P.mean_scale]
  apply P.mono
  intro z _
  by_cases clean : ¬scarce (mask z)
  · simpa only [ite_eq_left clean,mul_one] using each z clean
  · simp only [ite_eq_right clean,mul_zero]
    exact mass_nonneg hK _

def admitted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (B ζ : ℚ) (before fresh : ℕ) (mask : List Bool→Mask (u*v))
    (x : Seeded (Classes u v) (raw (u*v) B ζ) (before+fresh)) : Prop :=
  let t := Fin.cons x.1 x.2.1
  ∃ result tail,(CofinalChronologicalCleanAdmissionCm.screen_prefix rh grh t).read
      (List.ofFn x.2.2)=some (result,tail) ∧ hit B ζ (mask (tail.take fresh)) t

theorem mass (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (B ζ : ℚ) (before fresh : ℕ) (mask : List Bool→Mask (u*v))
    (fits : ∀ t : Fin (raw (u*v) B ζ+1)→Classes u v,
      (CofinalChronologicalCleanAdmissionCm.screen_prefix rh grh t).depth ≤ before) :
    prob (admitted rh grh B ζ before fresh mask) =
      (uniformWords fresh).mean (fun word=>prob (hit B ζ (mask (List.ofFn word)))) := by
  let ClassesWord := Fin (raw (u*v) B ζ+1)→Classes u v
  let screens := CofinalChronologicalCleanAdmissionCm.screen_prefix (u := u) (v := v) (n := raw (u*v) B ζ) rh grh
  let e := (swap (Classes u v) (raw (u*v) B ζ) (before+fresh)).trans (Equiv.prodComm _ _)
  have identified := prob_equiv e (fun x : ClassesWord × Word (before+fresh)=>
      ∃ a tail,(screens x.1).read (List.ofFn x.2)=some (a,tail) ∧
        hit B ζ (mask (tail.take fresh)) x.1)
  change prob (admitted rh grh B ζ before fresh mask) = _ at identified
  rw [identified,CofinalIdealWinningFloorCm.product_after_prefix screens before fresh fits
    (fun t bits=>hit B ζ (mask bits) t)]
  let order : ClassesWord × Word fresh≃Word fresh × ClassesWord := Equiv.prodComm _ _
  have switched := prob_equiv order (fun x=>hit B ζ (mask (List.ofFn x.1)) x.2)
  change prob (fun x : ClassesWord × Word fresh=>hit B ζ (mask (List.ofFn x.2)) x.1)=_ at switched
  rw [switched, prob_prod (fun word t => hit B ζ (mask (List.ofFn word)) t), CofinalIdealGenusFloorCm.uniformWords_mean]
  rfl

omit [Fact (2<u)] [Fact (2<v)] in
theorem floor (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B ζ : ℚ} (bp : (0:ℝ)<B) (zp : (0:ℝ)<ζ) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],u*v=N →
      ∀ {k : ℕ}, cap (u*v)≤2^k →
      ∀ (before fresh : ℕ) (mask : List Bool→Mask (u*v)),
        let cg := Link1AcceptedClosure.production_character_grh grh
        (∀ t : Fin (raw (u*v) B ζ+1)→Classes u v,
          (CofinalChronologicalCleanAdmissionCm.screen_prefix rh cg t).depth ≤ before) →
        (1/2:ℝ)≤(uniformWords fresh).prob (fun word=>¬scarce (mask (List.ofFn word))) →
        (1/4:ℝ)*exp (-((ζ:ℝ)/32*H N)) ≤ prob (admitted rh cg B ζ before fresh mask) := by
  filter_upwards [physical_floor rh grh bp zp] with N priced
  intro odd rough u v _ _ same k hK before fresh mask cg fits clean
  rw [mass rh cg B ζ before fresh mask fits]
  let L := uniformWords fresh
  let extractor := fun word : Word fresh=>mask (List.ofFn word)
  let event (word : Word fresh) : (Fin (raw (u*v) B ζ+1)→Classes u v)→Prop := hit B ζ (extractor word)
  have paid := priced odd rough u v same hK (Word fresh) L extractor clean
  have physical := CofinalIdealArrayMassCm.mean_eq (u:=u) (v:=v) (ι:=Fin (raw (u*v) B ζ+1)) hK L event
  refine paid.trans (physical.le.trans ?_)
  apply L.mono
  intro word _
  exact PrivateVirtualUniform.prob_transfer_le (le_refl _)

end CofinalPrivateOversampleAdmissionCm

#print axioms CofinalPrivateOversampleAdmissionCm.physical_floor
#print axioms CofinalPrivateOversampleAdmissionCm.mass
#print axioms CofinalPrivateOversampleAdmissionCm.floor
