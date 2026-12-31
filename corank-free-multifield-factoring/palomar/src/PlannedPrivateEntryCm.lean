/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateEntryCm
public import EnumeratedScheduleCm
public import BoundedBatchCm
import all PrivateStationMountCm

public section

/-! Read the selected plan directly into the private entry's resident
plan port, preserving the public input and cutoff. -/
noncomputable section
namespace PlannedPrivateEntryCm

open BitTape BitXCode
open PrivateArrayQuotaMountCm (Query)

abbrev Tape := NumericPrivateEntryCm.Tape

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def compactPort (i : Compact.Stack) : Tape := .inl (.inr i)
@[expose] def savedPlan : Tape := .inl (.inl (.inr .x))

private def wire : Link Pair.Port Tape where
  toSlot
    | .x => some (compactPort .x)
    | .arg => some (.inr .argument)
    | .first => some savedPlan
    | .second => some (.inr .ceiling)
  fromSlot
    | .inl (.inr .x) => some .x
    | .inr .argument => some .arg
    | .inl (.inl (.inr .x)) => some .first
    | .inr .ceiling => some .second
    | _ => none
  forward := by intro i p h; cases i <;> cases h <;> rfl
  backward := by
    rintro (((_ | port) | c) | extra) i h
    · cases h
    · cases port <;> cases h
      rfl
    · cases c <;> cases h
      rfl
    · cases extra <;> cases h <;> rfl

private def copy := Block.copy (compactPort .j) (.inr .argument) (by intro h; cases h)

def prepare := (copy.seq (wire.subcall (Pair.block EnumeratedScheduleCm.code))).seq
  (Block.clear (.inr .ceiling))

def block := prepare.draw.seq NumericPrivateEntryCm.block

@[expose] def clearSaved (s : Store Tape Cell) : Store Tape Cell
  | .inl (.inl (.inr .x)) => []
  | i => s i

@[expose] def plan (q : Query) (knobs probe rest : T) : T :=
  .pair knobs (.pair probe (.pair (PrivatePlanInputCm.rates q) rest))

@[expose] def start (q : Query) (knobs probe rest : T) (padding : ℕ) :=
  let k := EnumeratedScheduleCm.index (plan q knobs probe rest) padding
  clearSaved (NumericPrivateEntryCm.start q knobs probe rest (BoundedBatchCm.input q.N k))

private def scratch (m : Store Tape Cell) (arg sealTape : List Cell) : Store Tape Cell
  | .inr .argument => arg
  | .inr .ceiling => sealTape
  | i => m i

private def preparedInput (m : Store Tape Cell) (j : List Cell) :=
  Pair.setup (m (compactPort .x)) j [] []

private def preparedOutput (m : Store Tape Cell) :=
  Pair.setup (m (compactPort .x)) [] (m savedPlan) (Compact.bin 1)

private theorem prepare_from_pair (target : Store Tape Cell) (j : List Cell) (fee : ℕ)
    (publicIndex : target (compactPort .j) = j)
    (emptyArg : target (.inr .argument) = []) (emptySeal : target (.inr .ceiling) = [])
    (body : (Pair.block EnumeratedScheduleCm.code).Exec
      (preparedInput target j) (preparedOutput target) fee) :
    ∃ work, prepare.Exec (clearSaved target) target work := by
  let loaded := scratch (clearSaved target) j []
  let decoded := scratch target [] (Compact.bin 1)
  have tapeInput : clearSaved target (compactPort .j) = j := publicIndex
  have copyRun : copy.Exec (clearSaved target) loaded (3 * j.length + 4) :=
    Block.copy_exec _ _ _ tapeInput emptyArg rfl (by
      rintro (_ | i) h
      · rfl
      · cases i <;> first | rfl | exact (h rfl).elim | exact emptySeal)
  have actual := wire.subrun body (m := loaded) (s := decoded)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl)
    (by
      rintro (((a | b) | c) | extra) h
      · rfl
      · cases b <;> first | rfl | cases h
      · rfl
      · cases extra <;> first | rfl | cases h)
  have cleared : (Block.clear (.inr .ceiling)).Exec decoded target ((Compact.bin 1).length + 2) :=
    Block.clear_exec _ rfl emptySeal (by
      rintro (_ | i) h
      · rfl
      · cases i <;> first | rfl | exact emptyArg.symm | exact (h rfl).elim)
  exact ⟨_, (copyRun.seq actual).seq cleared⟩

private theorem publicSlots (N j cutoff : ℕ) :
    Compact.source N j cutoff .x = Compact.bin N ∧
      Compact.source N j cutoff .j = Compact.bin j := ⟨rfl, rfl⟩

theorem prepare_exec (N : ℕ) (p : T) (padding limit cutoff : ℕ)
    (target : Store Tape Cell)
    (publicState : ∀ i, target (compactPort i) = Compact.source N
      (BitYBatch.pack (EnumeratedScheduleCm.index p padding) limit) cutoff i)
    (wanted : target savedPlan = TreeIO.tape (EnumeratedScheduleCm.packet N p))
    (emptyArg : target (.inr .argument) = []) (emptySeal : target (.inr .ceiling) = []) :
    ∃ work, prepare.Exec (clearSaved target) target work := by
  let k := BitYBatch.pack (EnumeratedScheduleCm.index p padding) limit
  have inputEq : target (compactPort .x) = Compact.bin N :=
    (publicState .x).trans (publicSlots N k cutoff).1
  have indexEq : target (compactPort .j) = Compact.bin k :=
    (publicState .j).trans (publicSlots N k cutoff).2
  have body := Pair.exec (EnumeratedScheduleCm.counted N p padding limit)
  let fee := Pair.cost N k
    (BitZGate.fuel EnumeratedScheduleCm.code N k (EnumeratedScheduleCm.visits N p padding))
    (TreeIO.token (EnumeratedScheduleCm.packet N p)) 1
  have ready : (Pair.block EnumeratedScheduleCm.code).Exec
      (preparedInput target (Compact.bin k)) (preparedOutput target) fee := by
    simpa only [preparedInput, preparedOutput, inputEq, wanted, Pair.input, Pair.output,
      TreeIO.bin_token, k, fee] using body
  exact prepare_from_pair target _ _ indexEq emptyArg emptySeal ready

theorem reached (q : Query) (knobs probe rest : T) (padding : ℕ)
    {out : Store Tape Cell} {coins : List Bool} {work : ℕ}
    (actual : NumericPrivateEntryCm.block.Exec
      (NumericPrivateEntryCm.start q knobs probe rest
        (BoundedBatchCm.input q.N (EnumeratedScheduleCm.index (plan q knobs probe rest) padding))) out coins work) :
    ∃ paid, block.Exec (start q knobs probe rest padding) out coins paid := by
  let p := plan q knobs probe rest
  let k := EnumeratedScheduleCm.index p padding
  let target := NumericPrivateEntryCm.start q knobs probe rest (BoundedBatchCm.input q.N k)
  have output : target savedPlan = TreeIO.tape (EnumeratedScheduleCm.packet q.N p) := rfl
  obtain ⟨paid, decoded⟩ := prepare_exec q.N p padding (BitYCutoffCm.f k q.N) (BitYCutoffCm.f k q.N)
    target (fun _ => rfl) output rfl rfl
  exact ⟨paid + 1 + work, by simpa only [block, start, List.nil_append] using decoded.draw.seq actual⟩

end PlannedPrivateEntryCm

#print axioms PlannedPrivateEntryCm.prepare_exec
#print axioms PlannedPrivateEntryCm.reached
