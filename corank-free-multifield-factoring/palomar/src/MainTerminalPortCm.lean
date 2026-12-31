/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TerminalRelaxedTrialCm
public import MainTerminalMountCm
public import Wave3GMainTerminalTrial

@[expose] public section

/-! A reached Main residual opens the ranked terminal trial using the
field closure already on its parent frame. The serialized request uses
the actual residual prime and slope. The returned word restores the
parent prime on the algebraic side. -/
noncomputable section
namespace MainTerminalPortCm

open BitTape
open BitXCode (T)
open BitYSource.Rank (Request Job)
open BitYPublic.Floor.Rank (chosen decoded)
open MainInternalChildLoop (Outcome ordered)
open MainInternalRequestLoop (Word)
open FairStoppedSuffix (Reader)
open FairCursorLaw (mapped)
open SmallFactorStreamedTrials (ret transform read_map)
open AuxiliaryExecutedFrame (Mode)
open BitPrivatePointInput (rawTest)
open BitTape.Trial.Auxiliary (raised context runner exponent work space)
open FifthIncoming (fieldPrimes offsets)
open MainTerminalMountCm (mounted)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1700000

variable {N q : ℕ}

def reader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (source : Request N) (q : ℕ) (s : ZMod q) (M V y : ℕ)
    (kids : ℕ → Reader (Outcome N Word)) :=
  Wave3GTerminalTrial.trial rh grh q M V source.s.Q source.s.r y V s source.F
    source.params.bad source.params.room kids

/-- Exact agreement with the analytical Main terminal reader before
the parent algebraic prime is appended. Both invalid rank padding and
rejected candidate points preserve the reached suffix. -/
theorem reader_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (source : Request N) (s : ZMod q) (M V y : ℕ)
    (kids : ℕ → Reader (Outcome N Word))
    (qpos : 0 < q) (fieldPrime : source.s.Q ∈ fieldPrimes M)
    (offset : source.s.r ∈ offsets M) (box : 16 ≤ M*V) :
    (reader rh grh source q s M V y kids).read =
      TerminalRelaxedTrialCm.once (mounted source q s M V y kids) (.internal q s) rh grh := by
  rw [reader, Wave3GTerminalTrial.trial_read rh grh y V s source.F source.params.bad
    source.params.room kids qpos fieldPrime offset box]
  let r := mounted source q s M V y kids
  change _ = TerminalRelaxedTrialCm.once r (.internal q s) rh grh
  rw [TerminalRelaxedTrialCm.once_eq (r := r) (m := .internal q s) rfl rfl rfl rfl]
  congr 1
  funext i coins
  let decode := PhysicalStripRank.decode q M V source.s.Q source.s.r s.val i
  have decodeExact : (decoded (r.job i).p).1 = decode :=
    BitPrivateStripDecodePrice.decode_value q M V source.s.Q source.s.r s.val i
  change (match decode with
    | none => ret _
    | some v => BitAuxiliaryTrialCursor.point rh grh N q y V
      (AuxiliaryExecutedArguments.rational 1 source.s.Q source.s.r v)
      (AuxiliaryExecutedArguments.algebraic q source.F v) v (fun a =>
        BitAuxiliaryTrialCursor.children (fun p => (kids p).read) source.params.room
          (ordered V source.params.bad a.factors))) coins = _
  cases found : decode with
  | none =>
    rw [BitTape.Trial.got, decodeExact, found]
    rfl
  | some v =>
    have point : (r.job i).v = v := by
      unfold Job.v chosen
      rw [decodeExact, found]
      rfl
    rw [BitTape.Trial.got, decodeExact, found, point]
    cases raw : rawTest v
    · simp only [Option.isSome_some, Bool.true_and, Bool.false_eq_true, ite_false]
      unfold BitAuxiliaryTrialCursor.point BitPrivatePointInput.run
      rw [raw]
      rfl
    · simp only [Option.isSome_some, Bool.true_and, ite_true]
      rfl

/-- The local physical runner restores the reached residual key in
the algebraic part of its returned word, on the same coin suffix. -/
theorem restored_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (source : Request N) (s : ZMod q) (M V y : ℕ)
    (kids : ℕ → Reader (Outcome N Word))
    (qpos : 0 < q) (fieldPrime : source.s.Q ∈ fieldPrimes M)
    (offset : source.s.r ∈ offsets M) (box : 16 ≤ M*V) :
    (mapped (reader rh grh source q s M V y kids) (raised (.internal q s))).read =
      TerminalRelaxedTrialCm.trial (mounted source q s M V y kids) (.internal q s) rh grh := by
  rw [read_map, reader_eq rh grh source s M V y kids qpos fieldPrime offset box]
  rfl

theorem ticket (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (source : Request N) (s : ZMod q) (M V y : ℕ) (kids : ℕ → Reader (Outcome N Word))
    (qpos : 0 < q) (fieldPrime : source.s.Q ∈ fieldPrimes M)
    (offset : source.s.r ∈ offsets M) (box : 16 ≤ M*V)
    {entry resident : T} {P : Draw.Block Pair.Port} {d W : ℕ}
    (reports : ScreenReport.All P d)
    (ok : Trial.Ok entry (context (.internal q s) resident) (mounted source q s M V y kids) W) :
    let b := exponent entry d
    let scale := (N.size + W + 2)^b
    Private.Source.Ticket (runner entry P) (context (.internal q s) resident)
      (mounted source q s M V y kids) false
      (mapped (reader rh grh source q s M V y kids) (raised (.internal q s))).read
      (work b N W + scale * LateInternalGatePrices.genus y)
      (scale * LateInternalGatePrices.genus V) (space b N W) := by
  rw [restored_eq rh grh source s M V y kids qpos fieldPrime offset box]
  dsimp only
  exact TerminalRelaxedTrialCm.ticket
    (rh := rh) (grh := grh) (m := Mode.internal q s) reports ok

end MainTerminalPortCm

#print axioms MainTerminalPortCm.reader_eq
#print axioms MainTerminalPortCm.ticket
