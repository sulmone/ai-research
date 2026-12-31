/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GResidentMainPoint
public import Wave3GPhysicalFibreTape
public import Wave3GMainTerminalGuard

@[expose] public section

noncomputable section
namespace Wave3GMainTerminalTape

open Filter Real FiniteExpectation OriginalFieldLaw
open Wave3GPhysicalFibreTape (reaches decode)
open Wave3GPrivateTenMainInputs (sigma sigma_pos)
open FifthIncoming FifthIncomingPublic PhysicalAcceptedMoments
open scoped Classical Topology

def tape (B : ℚ) (N : ℕ) (large : 64≤N.size) {d : ℕ} (E : Set (Fin d→ℤ)) :
    Law (List (Option ℤ)) :=
  conditioned (OriginalFiniteCoefficientLaw.vectors (sigma N B) N.size (sigma_pos B large)
    ((by decide : 0<64).trans_le large) d) (reaches E)

theorem supported_of_mass (B : ℚ) (N : ℕ) (large : 64≤N.size) {d : ℕ}
    (E : Set (Fin d→ℤ)) (mp : 0<OriginalSignedRootTape.finiteMass N.size (sigma N B) E)
    (xs : List (Option ℤ)) (hx : xs∈(tape B N large E).support) : reaches E xs := by
  let P := OriginalFiniteCoefficientLaw.vectors (sigma N B) N.size (sigma_pos B large)
    ((by decide : 0<64).trans_le large) d
  have eq : P.prob (reaches E)=OriginalSignedRootTape.finiteMass N.size (sigma N B) E :=
    (Wave3GPhysicalFibreTape.physical_mean (sigma N B) N.size (sigma_pos B large)
      ((by decide : 0<64).trans_le large) E (fun _=>0)).1
  have pos : 0<P.prob (reaches E) := eq.symm ▸ mp
  change xs∈(conditioned P (reaches E)).support at hx
  rw [conditioned,dite_eq_left pos] at hx
  exact (Finset.mem_filter.mp hx).2

theorem actual_mean (B : ℚ) (N : ℕ) (large : 64≤N.size) {d : ℕ}
    (E : Set (Fin d→ℤ)) (mp : 0<OriginalSignedRootTape.finiteMass N.size (sigma N B) E)
    (F : (Fin d→ℤ)→ℝ) :
    (tape B N large E).mean (DyadicSearchLaw.completed F) =
      OriginalSignedRootTape.finiteMean N.size (sigma N B) E F := by
  have eq : (tape B N large E).mean (DyadicSearchLaw.completed F) =
      (tape B N large E).mean (fun xs => F (decode d xs)) := by
    apply (tape B N large E).congr
    intro xs hx
    unfold DyadicSearchLaw.completed
    exact ite_eq_left (supported_of_mass B N large E mp xs hx).1
  rw [eq]
  obtain ⟨mass,h⟩ := Wave3GPhysicalFibreTape.physical_mean (sigma N B) N.size (sigma_pos B large)
    ((by decide : 0<64).trans_le large) E F
  exact h (mass.symm ▸ mp)

/-- The terminal screen's actual retained Main coefficient law
still pays the field guard after the marked root observation. -/
theorem guard (B : ℚ) (bp : (0:ℝ)<B) (K : ℝ) (K0 : 0<K) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N in atTop, ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
    ∀ {n M Q r : ℕ}, n+2≤N.size →
    ∀ {b : Polynomial (ZMod 2)} (base : BaseFamily N n M b),
    Q∈fieldPrimes M → r∈offsets M → IsUnit (Q:ZMod N) →
    ∀ {q : ℕ} [Fact q.Prime], 2<q → log (q:ℝ)≤C*IntegerInputScales.H N →
    ∀ (s : ZMod q), admissible q Q r s → ∀ large : 64≤N.size,
    1-(tape B N large (FifthChildRootLaw.event (Q:=Q) (r:=r) (base.form Q r) s)).prob
      (accept (N:=N) Q r (base.form Q r))≤exp (-(K*IntegerInputScales.H N)) := by
  filter_upwards [Wave3GMainTerminalGuard.rejection K C K0 C0 (fun N=>sigma N B)
    (Wave3GResidentMainPoint.noise_above bp), Wave3GResidentMainPoint.noise_above bp]
    with N paid wider
  intro nz odd rough n M Q r fits b family hQ hr unit q _ q2 qcap s adm large
  let g := FifthChildRootLaw.system (family.form Q r) s q2 adm
  have index : log (g.index:ℝ)≤C*IntegerInputScales.H N := by
    rw [(FifthChildRootLaw.systemSize (family.form Q r) s q2 adm).2]
    exact qcap
  have price := paid odd rough fits family hQ hr unit g (fun _ => by change 0<1; decide)
    index wider ((by decide : 0<64).trans_le large)
  unfold rootLaw at price
  rw [FifthChildRootLaw.systemEvent (family.form Q r) s q2 adm] at price
  exact price

end Wave3GMainTerminalTape

#print axioms Wave3GMainTerminalTape.actual_mean
#print axioms Wave3GMainTerminalTape.guard
