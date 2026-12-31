/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScaleBandPlanCm

public section

/-! Scale the selected rational subtree and format the numerical
result into the mounted runtime band queue. -/
noncomputable section
namespace ScaleAndMountBandPlanCm

open BitTape BitXCode
open TreeIO (tape state)
open Stage3NumericMountCm (Query)
open ScaleBandJobCm (Spec)
open RunBandPlanCm (Port bank planPort emptyPair)

set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

private def scaleLink : Link Pair.Port Port where
  toSlot
    | .x => some planPort
    | .arg => some (.inr (.inl .arg))
    | .first => some (.inr (.inl .first))
    | .second => some (.inr (.inl .second))
  fromSlot
    | .inr (.inr ()) => some .x
    | .inr (.inl .arg) => some .arg
    | .inr (.inl .first) => some .first
    | .inr (.inl .second) => some .second
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_ | (i | u)) j h
    · cases h
    · cases i <;> cases h <;> rfl
    · cases u; cases h; rfl

private def arm := Order.Control.one (fun (_ : View Port Cell) i =>
  match i with | .inr (.inl .second) => .push (.bit true) | _ => .stay)

private def scale (path : List Bool) := scaleLink.subcall (ScaleBandPlanCm.block path)

def block (path : List Bool) := (arm.seq (scale path)).seq (RunBandPlanCm.format [true, true])

@[expose] def fee (path : List Bool) (q : Query) (raw : T) (xs : List Spec) :=
  1 + 1 + TreeIO.bill (ScaleBandPlanCm.fromPath path) (.pair (num q.N) raw)
    (ScaleBandPlanCm.output q xs) false (ScaleBandPlanCm.pathFee path q xs) + 1 +
    RunBandPlanCm.fee [true, true] (ScaleBandPlanCm.output q xs) (ScaleBandPlanCm.jobs q xs)

/-- The runtime job port receives the computed numerical windows.
The selected subtree supplies the finite rational coefficients. -/
theorem ready (path : List Bool) (q : Query) (raw : T) (xs : List Spec)
    (chosen : RunBandPlanCm.follow path (.pair (num q.N) raw) = ScaleBandPlanCm.coefficients q xs)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (prior history provenance : List Cell) :
    (block path).Exec
      (bank (CorrectedRuntimeBandQueueCm.input c s is [] prior history provenance)
        emptyPair (tape (.pair (num q.N) raw)))
      (bank (CorrectedRuntimeBandQueueCm.input c s is (ScaleBandPlanCm.jobs q xs) prior history provenance)
        emptyPair (tape (ScaleBandPlanCm.output q xs))) (fee path q raw xs) := by
  let runtime := CorrectedRuntimeBandQueueCm.input c s is [] prior history provenance
  let decoded := tape (.pair (num q.N) raw)
  let marked := bank runtime (Pair.setup [] [] [] [.bit true]) decoded
  have a : arm.Exec (bank runtime emptyPair decoded) marked 1 := by
    apply Order.Control.exec
    rintro (_ | (i | u))
    · rfl
    · cases i <;> rfl
    · cases u; rfl
  have b := scaleLink.subrun (ScaleBandPlanCm.physical path q raw xs chosen)
    (m := marked) (s := bank runtime emptyPair (tape (ScaleBandPlanCm.output q xs)))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (_ | (i | u)) different
      · rfl
      · cases i <;> first | rfl | cases different
      · cases u; cases different)
  let numericTail := T.pair (Stage3NumericMountCm.plan q) (RunBandPlanCm.jobs (ScaleBandPlanCm.jobs q xs))
  have c := RunBandPlanCm.ready [true, true] q.N numericTail (ScaleBandPlanCm.jobs q xs) rfl
    c s is prior history provenance
  exact (a.seq b).seq c

end ScaleAndMountBandPlanCm

#print axioms ScaleAndMountBandPlanCm.ready
