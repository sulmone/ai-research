/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainResidentStageCm
public import EnumeratedScheduleCm
public import Batteries.Tactic.OpenPrivate
import all EnumeratedScheduleCm

public section

/-! Decode the actual scheduled index from the cofinal Compact
input. Install the Main archive accessor options without modifying
the original caller's index, modulus, or band plan. -/
noncomputable section
namespace CofinalMainOptionsCm

open BitTape BitXCode BitYCost
open MainSettledSettingCm (options)
open ExpandedRadixRecoveryCm (injection)
open TreeIO (tape width)
open private selected from EnumeratedScheduleCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 135000

abbrev Tape := CofinalMainResidentStageCm.Tape

@[expose] def word (p : Compact.Stack) : Tape :=
  .inl (.inl (.inl (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original p))))

@[expose] def result : Tape := .inl (.inr (.inr .first))
@[expose] def argument : Tape := .inl (.inr (.inr .arg))
@[expose] def flag : Tape := .inl (.inr (.inr .second))

@[expose] def code : T :=
  let pair := OpenBoot.indexCode.mk (.literal .nil)
  let encode := T.app (.literal (.pair TreeIO.write .nil)) (pair.mk (.literal .nil))
  encode.mk (.literal (num 0))

@[expose] def visits (k : ℕ) := 16*(k.size+1)+40*width (options k .nil)+60

theorem counted (N k limit : ℕ) :
    Within code (BitXCursor.Heap.inputCode N (BitYBatch.pack k limit) [])
      (.pair (num (TreeIO.token (options k .nil))) (num 0)) (visits k) := by
  have index := selected N k limit
  have encoded := TreeIO.writes (options k .nil) [] .nil
  rw [List.append_nil] at encoded
  have calculated := (Within.app Within.literal ((index.mk Within.literal).mk Within.literal) encoded).mk
    (Within.literal (y:=num 0))
  rw [←TreeIO.number] at calculated
  exact calculated.mono (by unfold visits; omega)

private def pairPort : Pair.Port→Tape
  | .x => word .x
  | .arg => argument
  | .first => result
  | .second => flag

private def readOptions := injection pairPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

private def copy := Block.copy (word .j) argument (by nofun)

def block := copy.seq (readOptions.subcall (Pair.block code))

@[expose] def output (m : Store Tape Cell) (k : ℕ) :=
  Function.update m result (tape (options k .nil))

@[expose] def fare (N k limit : ℕ) :=
  3*(Compact.bin (BitYBatch.pack k limit)).length+4+1+
    Pair.cost N (BitYBatch.pack k limit)
      (BitZGate.fuel code N (BitYBatch.pack k limit) (visits k)) (TreeIO.token (options k .nil)) 0

theorem installed (m : Store Tape Cell) (N k limit : ℕ)
    (original : m (word .x)=Compact.bin N)
    (scheduled : m (word .j)=Compact.bin (BitYBatch.pack k limit))
    (cleanArg : m argument=[]) (cleanResult : m result=[]) (cleanFlag : m flag=[]) :
    block.Exec m (output m k) (fare N k limit) ∧ (output m k) (word .j)=m (word .j) := by
  let j := BitYBatch.pack k limit
  let copied := Function.update m argument (Compact.bin j)
  have source : copy.Exec m copied (3*(Compact.bin j).length+4) := by
    apply Block.copy_exec _ _ _ scheduled cleanArg
    · simp [copied,j]
    · intro i apart
      simp [copied,apart]
  have run := Pair.exec (counted N k limit)
  rw [Pair.output,TreeIO.bin_token] at run
  have emptyBin : Compact.bin 0=[] := by
    have width := Compact.bin_len 0
    rw [Nat.size_zero] at width
    exact List.length_eq_zero_iff.mp width
  have copiedX : copied (word .x)=Compact.bin N := by
    simpa only [copied,Function.update_of_ne (by nofun : word .x≠argument)] using original
  have derived := readOptions.subrun run (m:=copied) (s:=output m k)
    (by
      intro i
      cases i with
      | x => exact copiedX.symm
      | arg => change Compact.bin j=copied argument; simp [copied]
      | first => change []=copied result; simp [copied,show result≠argument by nofun,cleanResult]
      | second => change []=copied flag; simp [copied,show flag≠argument by nofun,cleanFlag])
    (by
      intro i
      cases i with
      | x => change Compact.bin N=output m k (word .x)
             simp [output,show word .x≠result by nofun,original]
      | arg => change []=output m k argument
               simp [output,show argument≠result by nofun,cleanArg]
      | first => change tape (options k .nil)=output m k result; simp [output]
      | second => change Compact.bin 0=output m k flag
                  simp [output,show flag≠result by nofun,cleanFlag,emptyBin])
    (by
      intro i absent
      have away (p : Pair.Port) : i≠pairPort p := by
        intro eq
        subst i
        rw [readOptions.forward p _ rfl] at absent
        cases absent
      have a : i≠argument := away .arg
      have b : i≠result := away .first
      simp [copied,output,a,b])
  exact ⟨source.seq derived,by simp [output,result,word]⟩

end CofinalMainOptionsCm

#print axioms CofinalMainOptionsCm.counted
#print axioms CofinalMainOptionsCm.installed
