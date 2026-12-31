/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ProbeSourceMountCm
public import ExactProbePlanNumbersCm
public import Batteries.Tactic.OpenPrivate
import all ProbeSourceMountCm

public section

/-! Feed the same probe preparation from the exact numerical geometry
and the unchanged saved plan. -/
noncomputable section
namespace ExactAuxProbeSourceMountCm

open BitTape BitTape.Packing BitXCode
open ProbeSourceMountCm (Port bank)
open private cat numeric ports frame copyGeo copyPlan bundle from ProbeSourceMountCm

set_option maxRecDepth 30000
set_option maxHeartbeats 5400000

def block := ((bundle.seq (numeric.subcall (TreeIO.body ExactProbePlanNumbersCm.code))).seq
  (Block.clear .flag)).seq (ports.subcall ProbePreparationPortsCm.block)

@[expose] def geo (q : ProbePlanNumbersCm.Query) := TreeIO.tape (ExactAuxDegreeMountCm.packet (ProbePlanNumbersCm.geometry q))
@[expose] def saved (q : ProbePlanNumbersCm.Query) := TreeIO.tape (ProbePlanNumbersCm.saved q)

@[expose] def start (q : ProbePlanNumbersCm.Query) := bank (geo q) (saved q) [] [] [] [] [] []

@[expose] def finish (q : ProbePlanNumbersCm.Query) :=
  bank (geo q) (saved q) [] (TreeIO.tape (ExactProbePlanNumbersCm.output q)) []
    (ProbeBookEntryCm.inputPrefix q.N (ExactProbePlanNumbersCm.degree q) (ProbePlanNumbersCm.cutoff q))
    (Compact.bin (FixedCompactProbeBudgetCm.fuel q.N)) (Arena.tally (FixedCompactProbeBudgetCm.fuel q.N))

private theorem bundle_exec (q : ProbePlanNumbersCm.Query) :
    ∃ work, bundle.Exec (start q)
      (bank (geo q) (saved q) [] (TreeIO.tape (ExactProbePlanNumbersCm.input q)) [.bit true] [] [] []) work := by
  let x := geo q
  let y := saved q
  let a := bank x y [] [] [] [] [] []
  let b := bank x y x [] [] [] [] []
  let c := bank x y x y [] [] [] []
  let d := bank x y [] (x ++ y) [] [] [] []
  let f := bank x y [] (TreeIO.tape (ExactProbePlanNumbersCm.input q)) [.bit true] [] [] []
  have left : copyGeo.Exec a b (3*x.length+4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by intro i z; cases i <;> first | rfl | exact (z rfl).elim)
  have right : copyPlan.Exec b c (3*y.length+4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by intro i z; cases i <;> first | rfl | exact (z rfl).elim)
  have joined := cat.subrun (Wire.Cat.exec x y) (m := c) (s := d)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i z; cases i <;> first | rfl | cases z)
  have framed : TreeIO.tape (ExactProbePlanNumbersCm.input q) = .bit false :: x ++ y := by
    simp [ExactProbePlanNumbersCm.input, geo, saved, x, y, TreeIO.tape, TreeIO.word, bits]
  have ready := Order.Control.exec frame d f (by intro i; cases i <;> first | rfl | exact framed.symm)
  exact ⟨_, ((left.seq right).seq joined).seq ready⟩

theorem exec (q : ProbePlanNumbersCm.Query) : ∃ work, block.Exec (start q) (finish q) work := by
  let x := geo q
  let p := saved q
  let view := bank x p [] (TreeIO.tape (ExactProbePlanNumbersCm.input q)) [.bit true] [] [] []
  let converted := bank x p [] (TreeIO.tape (ExactProbePlanNumbersCm.output q)) [.bit true] [] [] []
  let data := bank x p [] (TreeIO.tape (ExactProbePlanNumbersCm.output q)) [] [] [] []
  obtain ⟨_, paired⟩ := bundle_exec q
  have n := numeric.subrun (ExactProbePlanNumbersCm.exec q) (m := view) (s := converted)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have clear : (Block.clear .flag).Exec converted data 3 :=
    Block.clear_exec (a := [.bit true]) _ rfl rfl (by
      intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  obtain ⟨_, ready⟩ := ProbePreparationPortsCm.exec q.N (ExactProbePlanNumbersCm.degree q)
    (ProbePlanNumbersCm.cutoff q) (FixedCompactProbeBudgetCm.fuel q.N)
  have mounted := ports.subrun ready (m := data) (s := finish q)
    (by rintro (i | u); cases i <;> rfl; cases u; rfl)
    (by rintro (i | u); cases i <;> rfl; cases u; rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  exact ⟨_, ((paired.seq n).seq clear).seq mounted⟩

end ExactAuxProbeSourceMountCm

#print axioms ExactAuxProbeSourceMountCm.exec
