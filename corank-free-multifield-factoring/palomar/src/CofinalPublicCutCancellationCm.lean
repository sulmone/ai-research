/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPublicWinningTailCm
public import Batteries.Tactic.OpenPrivate
import all ReachedPublicBlockReaderCm

@[expose] public section

/-! An observed private prefix and a full winning run on the same word
determine a successful bounded public read. -/
noncomputable section
namespace CofinalPublicCutCancellationCm

open BitTape FairStoppedSuffix FairStoppedSuffix.Reader
open CofinalPublicWinningTailCm (Checked Landing finish factorFlag)
open ReachedPublicBlockReadbackCm (readerAt)
open private follow terminal_read from ReachedPublicBlockReaderCm

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 6100000

/-- Use a conservative bound for the full run. The prefix is observed
only to determine the reached control and store of the public reader. -/
theorem finish_of_whole (C : Checked) (land : Landing C) (budget : ℕ)
    {initial out : Store (CofinalPublicWinningTailCm.Full C) Cell} {start : C.raw.PC}
    {privateCoins publicBits wholeCoins tail : List Bool} {privateWork wholeWork : ℕ}
    (beforePublic : Draw.Runs C.raw.rule start initial land.pc land.store privateCoins privateWork)
    (whole : Draw.Runs C.raw.rule start initial C.raw.done out wholeCoins wholeWork)
    (sameWord : privateCoins ++ publicBits = wholeCoins ++ tail)
    (fits : wholeWork ≤ budget) (factor : out (.inl .flag) = [Cell.bit true]) :
    (finish C land budget).read publicBits = some (true, tail) := by
  obtain ⟨before,_,prefixRead⟩ := follow C.raw.rule C.raw.done C.raw.stopped beforePublic
  obtain ⟨total,paid,wholeRead⟩ := follow C.raw.rule C.raw.done C.raw.stopped whole
  have enough : total ≤ before + budget := by omega
  have reached := wholeRead (before + budget - total) tail
  rw [Nat.add_sub_of_le enough,terminal_read,← sameWord,prefixRead budget publicBits] at reached
  have observed : factorFlag (fun i => out (.inl i)) = true := by
    simp [factorFlag,factor]
  have publicRead :
      (readerAt C.raw land.pc land.store budget factorFlag).read publicBits = some (some true,tail) := by
    rw [readerAt,execute_bind,reached]
    change some ((some out).map (fun s => factorFlag (fun i => s (.inl i))),tail) = some (some true,tail)
    rw [Option.map_some,observed]
  rw [finish,execute_bind,publicRead]
  rfl

end CofinalPublicCutCancellationCm

#print axioms CofinalPublicCutCancellationCm.finish_of_whole
