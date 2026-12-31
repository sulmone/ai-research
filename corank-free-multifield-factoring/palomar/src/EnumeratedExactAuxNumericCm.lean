/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EnumeratedFreshNumericCm
public import ExactAuxDegreeMountCm
public import Batteries.Tactic.OpenPrivate
import all EnumeratedFreshNumericCm
public import FreshSetupBootCm
import all FreshSetupBootCm

public section

/-! Replace the rational geometry by the exact auxiliary degree and
height on the live numerical tape, retaining the plan and field count. -/
noncomputable section
namespace EnumeratedExactAuxNumericCm

open BitTape BitTape.Compact BitXCode BitYCost BitYFeasible
open FreshSetupBootCm (Knobs configured)
open EnumeratedFreshNumericCm (Tape bank plan)
open private compact from EnumeratedFreshNumericCm
open private numericLink from FreshSetupBootCm
open Stage3NumericMountCm (Query fields)

set_option maxRecDepth 26000
set_option maxHeartbeats 3400000

private def old := Stage3NumericMountCm.plan

private def room (q : Query) := q.N.size + (fields q).size

private theorem fast : Fast old room ExactAuxDegreeMountCm.packet := by
  have source : Fast old room old := Fast.input
  have N : Num old room Query.N :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), source.left⟩
  have count : Num old room fields :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), source.right.right.right⟩
  have degree := ExactAuxDegreeMountCm.degree_fast N
  have height := BitYSeed.heights N degree (ExactAuxDegreeMountCm.degree_small N)
  exact N.fast.pair ((degree.sub (.const 2)).fast.pair (height.fast.pair count.fast))

private def retimeCode := T.pair (.mk (BitYSeed.body fast) (.literal (.bit true))) .nil

private def retime := numericLink.subcall (TreeIO.body retimeCode)

private theorem calibrated (q : Query) :
    (TreeIO.body retimeCode).Exec (TreeIO.state (old q) true)
      (TreeIO.state (ExactAuxDegreeMountCm.packet q) true)
      (TreeIO.bill retimeCode (old q) (ExactAuxDegreeMountCm.packet q) true
        ((room q + 2) ^ BitYSeed.exp fast + 2)) :=
  TreeIO.one (Call.body ((BitYSeed.priced fast q _).mk Within.literal))

private theorem lift (N j cutoff : ℕ) (x y : T) (saved : List Cell) {charge : ℕ}
    (run : (TreeIO.body retimeCode).Exec (TreeIO.state x true) (TreeIO.state y true) charge) :
    (compact.subcall retime).Exec (bank (configured N j cutoff x) saved)
      (bank (configured N j cutoff y) saved) charge := by
  have atCompact := numericLink.subrun run
    (m := configured N j cutoff x) (s := configured N j cutoff y)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> cases h <;> rfl)
  exact compact.subrun atCompact (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)

def block := EnumeratedFreshNumericCm.block.seq (compact.subcall retime)

theorem exec (N : ℕ) (pos : 0 < N) (K : Knobs) (rest : T) (padding limit cutoff : ℕ) :
    let p := plan K rest
    let j := BitYBatch.pack (EnumeratedScheduleCm.index p padding) limit
    let saved := TreeIO.tape (EnumeratedScheduleCm.packet N p)
    ∃ work, block.Exec (bank (source N j cutoff) [])
      (bank (configured N j cutoff (ExactAuxDegreeMountCm.packet (K.query N pos))) saved) work := by
  intro p j saved
  obtain ⟨_, initial⟩ := EnumeratedFreshNumericCm.exec N pos K rest padding limit cutoff
  exact ⟨_, initial.seq (lift N j cutoff _ _ saved (calibrated (K.query N pos)))⟩

end EnumeratedExactAuxNumericCm

#print axioms EnumeratedExactAuxNumericCm.exec
