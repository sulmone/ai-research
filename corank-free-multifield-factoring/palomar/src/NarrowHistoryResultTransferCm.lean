/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowHistoryTwoPassCm
public import NarrowWideFactorMountCm

@[expose] public section

/-! Send the actual first/later certificates and latches to erasure. -/
noncomputable section
namespace NarrowHistoryResultTransferCm

open BitTape

set_option maxRecDepth 36000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 150000

abbrev History := NarrowHistoryTwoPassCm.Tape
abbrev Narrow := NarrowTwoPassCommitCm.Tape
abbrev Tape := History ⊕ Narrow
local instance : DecidableEq Tape := Classical.decEq _
local instance : DecidableEq Narrow := Classical.decEq _

inductive Item where
  | firstKeys | firstMiss | laterKeys | laterMiss
  deriving DecidableEq

def source : Item → History
  | .firstKeys=>NarrowFirstResultHandoffCm.firstAt
  | .firstMiss=>NarrowFirstResultHandoffCm.firstMiss
  | .laterKeys=>NarrowHistoryTwoPassCm.laterAt
  | .laterMiss=>NarrowHistoryTwoPassCm.laterMiss

def target : Item → Narrow
  | .firstKeys=>NarrowTwoPassCommitCm.firstKeys
  | .firstMiss=>NarrowTwoPassCommitCm.firstMiss
  | .laterKeys=>NarrowTwoPassCommitCm.laterKeys
  | .laterMiss=>NarrowTwoPassCommitCm.laterMiss

attribute [local simp] NarrowTwoPassCommitCm.firstKeys NarrowTwoPassCommitCm.firstMiss
  NarrowTwoPassCommitCm.laterKeys NarrowTwoPassCommitCm.laterMiss

def bank (h : Store History Cell) (n : Store Narrow Cell) : Store Tape Cell := Sum.elim h n
def copy (i : Item) := Block.copy (.inl (source i) : Tape) (.inr (target i)) (by nofun)
def block := (((copy .firstKeys).seq (copy .firstMiss)).seq (copy .laterKeys)).seq (copy .laterMiss)

def write (n : Store Narrow Cell) (k : Item) (cells : List Cell) : Store Narrow Cell :=
  fun p=>if p=target k then cells else n p

def completed (h : Store History Cell) (n : Store Narrow Cell) : Store Narrow Cell :=
  write (write (write (write n .firstKeys (h (source .firstKeys))) .firstMiss (h (source .firstMiss)))
    .laterKeys (h (source .laterKeys))) .laterMiss (h (source .laterMiss))

theorem one (h : Store History Cell) (n : Store Narrow Cell) (k : Item) (vacant : n (target k)=[]) :
    (copy k).Exec (bank h n) (bank h (write n k (h (source k)))) (3*(h (source k)).length+4) := by
  refine Block.copy_exec (m:=bank h n) (s:=bank h (write n k (h (source k))))
    (a:=h (source k)) (.inl (source k)) (.inr (target k)) (by nofun) rfl vacant ?_ ?_
  · change (if target k=target k then h (source k) else n (target k))=h (source k)
    rw [ite_eq_left rfl]
  · rintro (_|p) off
    · rfl
    · have h' : p≠target k := fun eq=>off (congrArg Sum.inr eq)
      change n p=(if p=target k then h (source k) else n p)
      rw [ite_eq_right h']

theorem reached (h : Store History Cell) (n : Store Narrow Cell) (vacant : ∀ i,n (target i)=[]) :
    ∃ work, block.Exec (bank h n) (bank h (completed h n)) work := by
  let a := write n .firstKeys (h (source .firstKeys))
  let b := write a .firstMiss (h (source .firstMiss))
  let c := write b .laterKeys (h (source .laterKeys))
  have first := one h n .firstKeys (vacant _)
  have marker := one h a .firstMiss (by simpa [a,write,target] using vacant .firstMiss)
  have second := one h b .laterKeys (by simpa [b,a,write,target] using vacant .laterKeys)
  have endMark := one h c .laterMiss (by simpa [c,b,a,write,target] using vacant .laterMiss)
  exact ⟨_,((first.seq marker).seq second).seq endMark⟩

theorem actual (h : Store History Cell) (n : Store Narrow Cell) (i : Item) :
    completed h n (target i)=h (source i) := by
  cases i <;> simp [completed,write,target]

end NarrowHistoryResultTransferCm

#print axioms NarrowHistoryResultTransferCm.reached
#print axioms NarrowHistoryResultTransferCm.actual
