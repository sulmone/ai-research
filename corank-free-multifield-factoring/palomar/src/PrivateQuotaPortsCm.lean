/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateArrayQuotaMountCm
public import BitTapeOrderControl
import all BitTapeOrderControl

public section

/-! Publish the scheduled 64-fold collection ceiling and the 32-fold
minimum retained count as two canonical binary ports. -/
noncomputable section
namespace PrivateQuotaPortsCm

open BitTape BitXCode BitYCost BitYFeasible
open PrivateArrayQuotaMountCm (Query raw target output)

@[expose] def room (q : Query) := (raw q).size + (target q).size + 1

@[expose] def retained (q : Query) := target q / 2

theorem retained_eq (q : Query) :
    retained q = Wave3GPrivateTenRows32.target q.N (PrivateArrayQuotaMountCm.B q) := by
  rw [retained, PrivateArrayQuotaMountCm.target_eq]
  omega

@[expose] def quotas (q : Query) := T.pair (num (target q)) (num (retained q))

private theorem fast : Fast output room quotas := by
  have number : Num output room target :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), (Fast.input (e := output) (w := room)).right⟩
  exact number.fast.pair (number.div (.const 2)).fast

private def packed := T.pair (.mk (BitYSeed.body fast) (.literal (.bit false))) .nil

private def extract : T :=
  .fst (.app (.literal (.pair TreeIO.parse .nil)) (.fst .env))

private def arm (_ : View Pair.Port Cell) : Pair.Port → Cmd Cell
  | .second => .push (.bit true)
  | _ => .stay

def block := ((Order.Control.one arm).seq (TreeIO.body packed)).seq (Pair.block extract)

private theorem decode (q : Query) :
    (Pair.block extract).Exec (TreeIO.state (quotas q) false)
      (Pair.setup (TreeIO.tape (quotas q)) [] (Compact.bin (target q)) (Compact.bin (retained q)))
      (Pair.cost (TreeIO.token (quotas q)) 0
        (BitZGate.fuel extract (TreeIO.token (quotas q)) 0 (40 * TreeIO.width (quotas q) + 15))
        (target q) (retained q)) := by
  let x := quotas q
  let e := BitXCursor.Heap.inputCode (TreeIO.token x) 0 []
  have input : Within (.fst .env) e (num (TreeIO.token x)) 2 := Within.env.left
  rw [TreeIO.number] at input
  have read := TreeIO.reads x [] .nil
  rw [List.append_nil] at read
  have returned : Within extract e (.pair (num (target q)) (num (retained q))) (40 * TreeIO.width x + 15) :=
    (Within.app Within.literal input read).left.mono (by omega)
  have seen := Pair.exec returned
  rw [Pair.input, Pair.output, TreeIO.bin_token] at seen
  exact seen

theorem exec (q : Query) : ∃ work, block.Exec (TreeIO.state (output q) false)
    (Pair.setup (TreeIO.tape (quotas q)) [] (Compact.bin (target q)) (Compact.bin (retained q))) work := by
  have ready := Order.Control.exec arm (TreeIO.state (output q) false) (TreeIO.state (output q) true)
    (by intro i; cases i <;> rfl)
  have p : Call packed (output q) (.pair (quotas q) (.bit false)) ((room q + 2) ^ BitYSeed.exp fast + 2) :=
    Call.body ((BitYSeed.priced fast q _).mk Within.literal)
  exact ⟨_, (ready.seq (TreeIO.one p)).seq (decode q)⟩

end PrivateQuotaPortsCm

#print axioms PrivateQuotaPortsCm.exec
#print axioms PrivateQuotaPortsCm.retained_eq
