/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOrdinaryCountCm
public import MainFibreConditionalTail
public import Wave3GMainTerminalTape
import all MainFibreConditionalTail

@[expose] public section

/-! Transport the marked ordinary-count tail to the completed
retimed resident coefficient tape. -/
noncomputable section
namespace MainMarkedCountTailCm

open Finset Real FifthIncoming
open MainParentChildIncidences (carrier tapeForm)
open FieldIncidences (candidates)
open FifthChildRootLaw (event)
open FifthChildPointCase (value)
open OriginalSignedRootTape (finiteMean finiteMass)
open Wave3GPrivateTenMainInputs (sigma sigma_pos)
open PhysicalFiniteSampler (decode)
open VectorCoefficientLaw (listed)
open MainFibreConditionalTail (thresholdFail)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 5900000

variable {N n q y cut M V Q r : ℕ}

def count (f : FieldIncidences.Form (n+2)) (s : ZMod q) (x : Fin (n+2) → ℤ) : ℝ :=
  ∑ v∈childBox q y M V Q r s, ScalarPopulations.ordinary cut (value q Q r f v x)

theorem reached {B : ℚ} [Fact q.Prime] (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (big : 64≤N.size)
    (supported : 0<finiteMass N.size (sigma N B) (event (Q:=Q) (r:=r) f s)) :
    let E := event (Q:=Q) (r:=r) f s
    let L := Wave3GMainTerminalTape.tape B N big E
    let Z := count (y:=y) (cut:=cut) (M:=M) (V:=V) (Q:=Q) (r:=r) f s
    let μ := finiteMean N.size (sigma N B) E Z
    ∀ (S : ℝ) (A F : (Fin (n+2)→ℤ)→ℝ) (k : ℕ) (K K' : ℝ),
      0<S → (∀ x,Z x=A x+F x) →
      finiteMean N.size (sigma N B) E (fun x => |A x/S-1|)≤1/64 →
      finiteMean N.size (sigma N B) E (fun x => |A x/S-1|^k)≤K' →
      finiteMean N.size (sigma N B) E (fun x => (F x/S)^2)≤K → K≤1/1024 →
      L.prob (fun xs => μ/2 < |((candidates (tapeForm Q r f xs) (carrier y M V Q r) cut q s.val).card:ℝ)-μ|) ≤
        64*K+8^k*K' := by
  intro E L Z μ S A F k K K' Sp decomp proxyOne proxyHigh res2 Ksmall
  have jPos : 0<N.size := (by decide : 0<64).trans_le big
  have analytic := MainFibreConditionalTail.centered E jPos (sigma_pos B big) supported S Sp Z A F decomp
    k K K' proxyOne proxyHigh res2 Ksmall false
  have same : L.prob (fun xs => μ/2 < |((candidates (tapeForm Q r f xs) (carrier y M V Q r) cut q s.val).card:ℝ)-μ|) =
      finiteMean N.size (sigma N B) E (fun x => thresholdFail μ (Z x) false) := by
    rw [←Wave3GMainTerminalTape.actual_mean B N big E supported]
    apply L.congr
    intro xs mem
    have point := Wave3GMainTerminalTape.supported_of_mass B N big E supported xs mem
    unfold DyadicSearchLaw.completed
    rw [ite_eq_left point.1]
    have card := MainMarkedOrdinaryCountCm.count (y:=y) (cut:=cut) (V:=V) f s hq hr (decode (n+2) xs) point.2
    change Z (decode (n+2) xs)=((candidates (tapeForm Q r f xs) (carrier y M V Q r) cut q s.val).card:ℝ) at card
    change (if μ/2 < |((candidates (tapeForm Q r f xs) (carrier y M V Q r) cut q s.val).card:ℝ)-μ| then 1 else 0) =
      thresholdFail μ (Z (decode (n+2) xs)) false
    rw [←card]
    rfl
  rw [same]
  exact analytic

end MainMarkedCountTailCm

#print axioms MainMarkedCountTailCm.reached
