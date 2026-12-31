/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SharedRootDrawCm
public import BitNumericalRationalSetup
public import RoughReachedSetupData
import all BitNumericalRationalSetup
import all RoughReachedSetupData

@[expose] public section

namespace Wave3FFreshAddress

open MainInternalChildLoop (Outcome)
open FairStoppedSuffix Reader FiniteExpectation
open SharedRootDrawCm RoughInitializedSetupPacket
open scoped Classical

abbrev Packet (N n : ℕ) := (ℕ × ℕ) × List (Outcome N (Accepted n))

/-- Draw a new rational address for the requested height, then keep
that address for every coefficient slot. -/
noncomputable def reader {N n : ℕ} [NeZero N] (M fields : ℕ) (test : ℕ → Bool)
    (base : ℕ → ℕ → FieldIncidences.Form (n+2)) : Reader (Outcome N (Packet N n)) :=
  (RoughRationalPacketPrefix.reader N M (N.size^3) (N.size^2) test).bind fun head =>
    match head with
    | .failed => .done .failed
    | .factor d proper => .done (.factor d proper)
    | .row (Q,r) => (poolReader base Q r fields).bind fun rows => .done (.row ((Q,r), rows))

noncomputable def run {N n : ℕ} [NeZero N] (M fields : ℕ) (test : ℕ → Bool)
    (base : ℕ → ℕ → FieldIncidences.Form (n+2)) (bits : List Bool) :
    Option (Outcome N (Packet N n) × List Bool) :=
  (BitNumericalRationalSetup.run N M (N.size^3) (N.size^2) test bits).bind fun (head, tail) =>
    match head with
    | .failed => some (.failed, tail)
    | .factor d proper => some (.factor d proper, tail)
    | .row (Q,r) => (poolRun base Q r fields tail).map fun (rows, rest) => (.row ((Q,r), rows), rest)

/-- The numerical rational reader supplies the address. The physical
coefficient reader starts at its unread suffix. -/
theorem read_eq {N n : ℕ} [NeZero N] (M fields : ℕ) (test : ℕ → Bool)
    (base : ℕ → ℕ → FieldIncidences.Form (n+2)) (bits : List Bool) :
    (reader (N:=N) M fields test base).read bits = run M fields test base bits := by
  rw [reader, execute_bind, RoughRationalPacketPrefix.read_eq, run, BitNumericalRationalSetup.run_eq]
  cases first : RoughRationalPacketPrefix.run N M (N.size^3) (N.size^2) test bits with
  | none => rfl
  | some pair =>
    obtain ⟨head, tail⟩ := pair
    cases head with
    | failed => rfl
    | factor => rfl
    | row address =>
      obtain ⟨Q,r⟩ := address
      simp only [Option.bind_some, execute_bind, pool_read]
      cases poolRun (N:=N) base Q r fields tail with
      | none => rfl
      | some data => cases data; rfl

/-- The fresh address and the independent fields have the joint
stopped law. A proper factor in the address stage ends the read. -/
theorem mean_eq {N n : ℕ} [NeZero N] (positive : 0 < N.size)
    (M fields : ℕ) (test : ℕ → Bool)
    (base : ℕ → ℕ → FieldIncidences.Form (n+2)) (pay : Outcome N (Packet N n) → ℝ) :
    (reader M fields test base).mean pay =
      OriginalRationalFieldExecution.uniform (fun t : PhysicalRationalBits.DrawBits M (N.size^3) (N.size^2) =>
        match RoughRationalPacketPrefix.evaluated test t with
        | .failed => pay .failed
        | .factor d proper => pay (.factor d proper)
        | .row (Q,r) => (Link1SubpoolClosure.independent (coefficientLaw N n positive) fields).mean
            (fun xs => pay (.row ((Q,r), evaluated base Q r fields xs)))) := by
  rw [reader, mean_bind, RoughRationalPacketPrefix.mean_eq]
  apply congrArg OriginalRationalFieldExecution.uniform
  funext t
  cases RoughRationalPacketPrefix.evaluated (N:=N) test t with
  | failed => rfl
  | factor => rfl
  | row address =>
    obtain ⟨Q,r⟩ := address
    rw [mean_bind, pool_mean positive]
    rfl

open private read_zero from RoughReachedSetupData

theorem address_supported {N n : ℕ} [NeZero N]
    (M fields : ℕ) (test : ℕ → Bool) (correct : ∀q, test q = true ↔ q.Prime)
    (base : ℕ → ℕ → FieldIncidences.Form (n+2)) {Q r : ℕ}
    {rows : List (Outcome N (Accepted n))} {bits tail : List Bool}
    (seen : run M fields test base bits = some (.row ((Q,r), rows), tail)) :
    Q ∈ FifthIncoming.fieldPrimes M ∧ r ∈ FifthIncoming.offsets M := by
  unfold run at seen
  rw [BitNumericalRationalSetup.run_eq] at seen
  cases step : RoughRationalPacketPrefix.run N M (N.size^3) (N.size^2) test bits with
  | none => simp [step] at seen
  | some pair =>
    obtain ⟨head, last⟩ := pair
    cases head with
    | failed => simp [step] at seen
    | factor => simp [step] at seen
    | row address =>
      obtain ⟨p,s⟩ := address
      cases rest : poolRun (N:=N) base p s fields last with
      | none => simp [step, rest] at seen
      | some data =>
        obtain ⟨fields', doneBits⟩ := data
        have returned : Outcome.row ((p,s), fields') = (Outcome.row ((Q,r), rows) : Outcome N (Packet N n)) :=
          congrArg Prod.fst (Option.some.inj (by
            simpa only [step, Option.bind_some, rest, Option.map_some] using seen))
        have packet := Outcome.row.inj (N:=N) returned
        have sameQ : p = Q := congrArg (fun packet => packet.1.1) packet
        have sameR : s = r := congrArg (fun packet => packet.1.2) packet
        subst p
        subst s
        let R := RoughRationalPacketPrefix.reader N M (N.size^3) (N.size^2) test
        let bad (o : Outcome N (ℕ×ℕ)) : ℝ :=
          if o = .row (Q,r) then 1 else 0
        by_contra unsupported
        have zero : R.mean bad = 0 := by
          rw [RoughRationalPacketPrefix.mean_eq]
          unfold OriginalRationalFieldExecution.uniform
          apply div_eq_zero_iff.mpr
          left
          apply Finset.sum_eq_zero
          intro t _
          dsimp only [bad]
          rw [ite_eq_right]
          exact fun hit => unsupported (RoughReachedSetupData.evaluated_supported test correct t hit)
        have hread : R.read bits = some (.row (Q,r), last) :=
          (RoughRationalPacketPrefix.read_eq _ _ _ _ _ _).trans step
        have impossible := read_zero R bad (fun _ => by dsimp [bad]; split <;> norm_num) zero hread
        norm_num [bad] at impossible

end Wave3FFreshAddress

#print axioms Wave3FFreshAddress.read_eq
#print axioms Wave3FFreshAddress.mean_eq
#print axioms Wave3FFreshAddress.address_supported
