/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainSignedContextCm
public import RetimedMainNoiseResidentCm

public section

/-! Open the first verified Main occurrence and its actual compact
probe book from the cofinal ports. Place the emitted field key at the
input of the Main context formatter. -/
noncomputable section
namespace CofinalMainResidentReadCm

open BitTape BitXCode
open ExpandedRadixRecoveryCm (injection sub overlay overlay_at)
open CofinalMainSignedMountCm (mainPort)
open CofinalMainSignedContextCm (Tape keyPort)
open TreeIO (tape)

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5800000
set_option synthInstance.maxSize 135000

@[expose] def corePort (i : FreshSetupEntryCm.Tape) : CofinalMainSignedMountCm.Cofinal :=
  mainPort (PrivateThenSetupCm.setupPort (.inl i))

private theorem corePort_injective : Function.Injective corePort := by
  intro i j h
  have both : PrivateThenSetupCm.setupPort (.inl i)=PrivateThenSetupCm.setupPort (.inl j) :=
    Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))
  rcases i with ((i|i)|i) <;> rcases j with ((b|b)|b) <;>
    cases both <;> rfl

@[expose] def readerPort : CompactSourcePlanCm.Tape → Tape
  | .inl p => .inl (.inl (corePort p))
  | .inr .x => keyPort
  | .inr p => .inr (.inr p)

private theorem readerPort_injective : Function.Injective readerPort := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (corePort_injective (Sum.inl.inj (Sum.inl.inj h)))
  · cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> cases h <;> rfl

def reader := injection readerPort readerPort_injective

def block : Block Tape := reader.subcall MainSettledAccessorCm.block

@[expose] def core (m : Store Tape Cell) : Store FreshSetupEntryCm.Tape Cell :=
  fun i => m (readerPort (.inl i))

theorem mounted (m : Store Tape Cell) (before after : Store CompactSourcePlanCm.Tape Cell)
    (work : ℕ) (run : MainSettledAccessorCm.block.Exec before after work)
    (archive : ∀ i, before (.inl i)=core m i)
    (registers : ∀ i, before (.inr i)=m (readerPort (.inr i))) :
    block.Exec m (overlay reader m after) work ∧
      overlay reader m after keyPort=after (.inr .x) := by
  have same (i : CompactSourcePlanCm.Tape) : before i=m (readerPort i) := by
    cases i with
    | inl p => exact archive p
    | inr p => exact registers p
  exact ⟨sub reader readerPort (fun _=>rfl) run same,overlay_at reader _ _ rfl⟩

theorem reached_key (m : Store Tape Cell) (resident : Store FreshSetupEntryCm.Tape Cell)
    (options key : T) (work : ℕ)
    (physical : MainSettledAccessorCm.block.Exec
      (CompactSourcePlanCm.bank resident [] [] (tape options) [])
      (CompactSourcePlanCm.bank resident (tape key) [] [] [.bit true]) work)
    (reachedArchive : ∀ i, resident i=core m i)
    (keyBlank : m keyPort=[]) (argBlank : m (readerPort (.inr .arg))=[])
    (optionsReady : m (readerPort (.inr .first))=tape options)
    (flagBlank : m (readerPort (.inr .second))=[]) :
    let out := overlay reader m (CompactSourcePlanCm.bank resident (tape key) [] [] [.bit true])
    block.Exec m out work ∧ out keyPort=tape key ∧ ∀ i, core out i=resident i := by
  intro out
  have reg (i : Pair.Port) : CompactSourcePlanCm.bank resident [] [] (tape options) [] (.inr i) =
      m (readerPort (.inr i)) := by
    cases i
    · exact keyBlank.symm
    · exact argBlank.symm
    · exact optionsReady.symm
    · exact flagBlank.symm
  obtain ⟨run,keyEq⟩ := mounted m _ _ work physical reachedArchive reg
  refine ⟨run,keyEq,?_⟩
  intro i
  exact overlay_at reader _ _ (i:=.inl i) rfl

end CofinalMainResidentReadCm

#print axioms CofinalMainResidentReadCm.reached_key
