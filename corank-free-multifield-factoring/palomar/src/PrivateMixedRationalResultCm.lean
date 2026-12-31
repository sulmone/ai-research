/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedRationalRunCm
public import ExpandedRadixRecoveryCm

public section

/-! Decode the outcome of the actual rational fold. Publish a
modulus-width residue and the exact failure, row, or safe-factor tag. -/
noncomputable section
namespace PrivateMixedRationalResultCm

open BitTape
open MainInternalChildLoop (Outcome)

set_option maxRecDepth 34000
set_option maxHeartbeats 5200000

abbrev Fold := PrivateMixedRationalRunCm.Tape
abbrev Tape := Fold ⊕ Unit

@[expose] def bank (fold : Store Fold Cell) (modulus : List Cell) : Store Tape Cell :=
  Sum.elim fold (fun _=>modulus)

@[expose] def valueAt : Tape := .inl (.inr (.inr (.inl .first)))
@[expose] def tagAt : Tape := .inl (.inr (.inr (.inl .second)))

private def port : ReachedRationalPortCm.Tape → Tape
  | .inl p => .inl (.inr (.inr (.inl p)))
  | .inr () => .inr ()

private def link : Link ReachedRationalPortCm.Tape Tape where
  toSlot i := some (port i)
  fromSlot
    | .inl (.inr (.inr (.inl p))) => some (.inl p)
    | .inr () => some (.inr ())
    | _ => none
  forward := by rintro (_|u) j h; cases h; rfl; cases u; cases h; rfl
  backward := by
    rintro ((_|(_|(_|_)))|u) i h <;> cases h
    all_goals rfl

def block := link.subcall ReachedRationalPortCm.block

theorem reached {N : ℕ} (positive : 0<N) (raw : Store Fold Cell) (y : Outcome N (ZMod N)) (tick : ℕ)
    (actual : ∀ p : Pair.Port, raw (.inr (.inr (.inl p))) = TreeIO.state (ReachedRationalPortCm.report y tick) true p) :
    ∃ out, block.Exec (bank raw (Compact.bin N)) out (ReachedRationalPortCm.price y tick) ∧
      out valueAt = Pick.Scalar.num N.size (ReachedRationalPortCm.value y) ∧
      out tagAt = Compact.bin (ReachedRationalPortCm.tagNumber y) ∧
      ∀ p, out (.inl (.inl p)) = raw (.inl p) := by
  let endState := ReachedRationalPortCm.output y tick
  let out := ExpandedRadixRecoveryCm.overlay link (bank raw (Compact.bin N)) endState
  have linked := ExpandedRadixRecoveryCm.sub link port (fun _=>rfl)
    (ReachedRationalPortCm.exec positive y tick) (m:=bank raw (Compact.bin N)) (by
      rintro (p|u)
      · exact (actual p).symm
      · cases u; rfl)
  refine ⟨out,linked,?_,?_,fun p=>?_⟩
  · exact ExpandedRadixRecoveryCm.overlay_at link (bank raw (Compact.bin N)) endState
      (i:=.inl .first) (j:=valueAt) rfl
  · exact ExpandedRadixRecoveryCm.overlay_at link (bank raw (Compact.bin N)) endState
      (i:=.inl .second) (j:=tagAt) rfl
  · exact ExpandedRadixRecoveryCm.overlay_off link (bank raw (Compact.bin N)) endState (j:=.inl (.inl p)) rfl

end PrivateMixedRationalResultCm

#print axioms PrivateMixedRationalResultCm.reached
