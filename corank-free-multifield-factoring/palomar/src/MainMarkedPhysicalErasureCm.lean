/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedNativeChildExchangeCm
public import MainMarkedOctaveDebitCm

@[expose] public section

/-! Charge the actual weighted erase count of one possible child label
over the physical parent octaves. Both ends see the same sampled word. -/
noncomputable section
namespace MainMarkedPhysicalErasureCm

open Finset Real FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (rationalCutoff)
open Wave3GPrivateTenMainInputs (fieldHeight width degree sigma_pos law)
open MainMarkedOctaveNormalizationCm (weight)
open MainMarkedOctaveDebitCm (load)
open MainParentChildIncidences (carrier tapeForm)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 7200000

theorem weight_nonneg (N e e' : ℕ) (B : ℚ) (p : ℕ) : 0≤weight N e e' B p := by
  unfold weight MainMarkedOctaveNormalizationCm.population childReference MainMarkedOctaveNormalizationCm.ordinary
    FixedContentBand.dens PhysicalSmoothProjection.density SmoothRatios.Ψ
  positivity

def raw {n q : ℕ} (B : ℚ) (N e e' : ℕ) (J : Finset ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop)
    (z : PhysicalRootedLaw.Tape) (s : ZMod q) : ℝ :=
  let Q := z.1.1
  let r := z.1.2
  let xs := z.2
  let F := tapeForm Q r (f Q r) xs
  let S := carrier (rationalCutoff N) (fieldHeight N) (width N B e) Q r
  ∑k∈J,∑p∈CompleteBandMoment.band (2^k),∑t∈range p,
    if marked Q r (f Q r) (t:ZMod p) xs ∧ bad Q r s xs then
      weight N e e' B p*(FieldIncidences.X F S (2^e') p t q s.val:ℝ) else 0

theorem charge {N n q : ℕ} [Fact q.Prime] {B : ℚ} (e e' : ℕ) (J : Finset ℕ)
    (big : 64≤N.size) (env : 0 < envSize (fieldHeight N)) (deg : degree N=n+2)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop)
    (Qq : ∀ Q∈fieldPrimes (fieldHeight N),Q.Coprime q) (Nq : ¬q∣N)
    (op : ∀ Q∈fieldPrimes (fieldHeight N),∀ r∈offsets (fieldHeight N),
      FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ)) :
    let P := law N B big env
    P.mean (fun z=>∑s : ZMod q,raw B N e e' J f bad z s)≤
      PhysicalRootedLaw.count P (PhysicalRootedLaw.mark f)
        (fun z=>if bad z.1.1.1 z.1.1.2 z.2 z.1.2 then ∑k∈J,load B N e e' (2^k) f z.1.1.1 z.1.1.2 z.2 z.1.2 else 0) := by
  intro P
  unfold PhysicalRootedLaw.count
  apply P.mono
  intro z hz
  obtain ⟨address,word⟩ := mem_sigma.mp hz
  have hQ := (mem_product.mp address).1
  have hr := (mem_product.mp address).2
  let Q := z.1.1
  let r := z.1.2
  let xs := z.2
  have len : xs.length=n+2 := (LateMainSourceWordSupport.word (sigma_pos B big)
    ((by decide : 0 < 64).trans_le big) (degree N) word).1.trans deg
  apply sum_le_sum
  intro s _
  by_cases full : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  · have point (k : ℕ) := MainMarkedNativeChildExchangeCm.term (y:=rationalCutoff N) (M:=fieldHeight N) (V:=width N B e)
      (Y:=2^e') (P:=2^k) (f Q r) xs len full (Qq _ hQ) Nq (op _ hQ _ hr) s (weight N e e' B)
      (fun p _=>weight_nonneg N e e' B p) (fun p t => marked Q r (f Q r) (t:ZMod p) xs) (bad Q r s xs)
    have total := sum_le_sum (s:=J) (fun k _=>point k)
    change raw B N e e' J f bad z s≤_ at total
    by_cases mark : marked Q r (f Q r) s xs <;> by_cases failure : bad Q r s xs <;>
      simpa only [PhysicalRootedLaw.mark, Q,r,xs,mark,failure,true_and,false_and,and_false,ite_true,ite_false,sum_const_zero,
        load] using total
  · have absent (p t : ℕ) : ¬marked Q r (f Q r) (t:ZMod p) xs :=
      fun h=>full ((FifthIncomingDebit.markSupport (f Q r) (t:ZMod p) h.1 len).mp h).1
    have absentChild : ¬marked Q r (f Q r) s xs :=
      fun h=>full ((FifthIncomingDebit.markSupport (f Q r) s h.1 len).mp h).1
    have no (p t : ℕ) : ¬(marked Q r (f Q r) (t:ZMod p) xs ∧ bad Q r s xs) :=
      fun h=>absent p t h.1
    have hfalse : ¬PhysicalRootedLaw.mark f z s := absentChild
    rw [ite_eq_right hfalse]
    unfold raw
    exact sum_nonpos (fun k _=>sum_nonpos (fun p _=>sum_nonpos (fun t _=>by
      rw [ite_eq_right (no p t)])))

end MainMarkedPhysicalErasureCm

#print axioms MainMarkedPhysicalErasureCm.charge
