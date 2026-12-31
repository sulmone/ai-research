/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ProbePlanNumbersCm

public section

/-! Read the current geometry and saved plan from their resident tapes
and fill the probe header and clock. -/
noncomputable section
namespace ProbeSourceMountCm

open BitTape BitTape.Packing BitXCode
open scoped Classical

set_option maxRecDepth 30000
set_option maxHeartbeats 5400000

inductive Port where
  | geometry | plan | leftCopy | rightCopy | flag | prep | fuel | clock
  deriving DecidableEq

@[expose] instance : Fintype Port :=
  ⟨{.geometry, .plan, .leftCopy, .rightCopy, .flag, .prep, .fuel, .clock}, by intro i; cases i <;> simp⟩

@[expose] def bank (geo plan left right flag prep fuel clock : List Cell) : Store Port Cell
  | .geometry => geo
  | .plan => plan
  | .leftCopy => left
  | .rightCopy => right
  | .flag => flag
  | .prep => prep
  | .fuel => fuel
  | .clock => clock

private def cat : Link Once.Port Port where
  toSlot | .x => some .leftCopy | .out => some .rightCopy
  fromSlot | .leftCopy => some .x | .rightCopy => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

private def numeric : Link Pair.Port Port where
  toSlot | .x => some .rightCopy | .arg => some .leftCopy | .first => some .prep | .second => some .flag
  fromSlot
    | .rightCopy => some .x | .leftCopy => some .arg
    | .prep => some .first | .flag => some .second | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

private def ports : Link ProbePreparationPortsCm.Tape Port where
  toSlot
    | .inl .x => some .rightCopy | .inl .arg => some .leftCopy
    | .inl .first => some .prep | .inl .second => some .fuel | .inr () => some .clock
  fromSlot
    | .rightCopy => some (.inl .x) | .leftCopy => some (.inl .arg)
    | .prep => some (.inl .first) | .fuel => some (.inl .second) | .clock => some (.inr ())
    | _ => none
  forward := by
    rintro (i | u) j h
    · cases i <;> cases h <;> rfl
    · cases u
      cases h
      rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

private def frame (_ : View Port Cell) : Port → Cmd Cell
  | .rightCopy => .push (.bit false)
  | .flag => .push (.bit true)
  | _ => .stay

private def copyGeo := Block.copy Port.geometry Port.leftCopy (by decide)
private def copyPlan := Block.copy Port.plan Port.rightCopy (by decide)
private def bundle := ((copyGeo.seq copyPlan).seq (cat.subcall Wire.Cat.block)).seq (Order.Control.one frame)

def block := ((bundle.seq (numeric.subcall (TreeIO.body ProbePlanNumbersCm.code))).seq
  (Block.clear .flag)).seq (ports.subcall ProbePreparationPortsCm.block)

@[expose] def geo (q : ProbePlanNumbersCm.Query) := TreeIO.tape (Stage3NumericMountCm.plan (ProbePlanNumbersCm.geometry q))
@[expose] def saved (q : ProbePlanNumbersCm.Query) := TreeIO.tape (ProbePlanNumbersCm.saved q)

@[expose] def start (q : ProbePlanNumbersCm.Query) := bank (geo q) (saved q) [] [] [] [] [] []

@[expose] def finish (q : ProbePlanNumbersCm.Query) :=
  bank (geo q) (saved q) [] (TreeIO.tape (ProbePlanNumbersCm.output q)) []
    (ProbeBookEntryCm.inputPrefix q.N (ProbePlanNumbersCm.degree q) (ProbePlanNumbersCm.probeWidth q))
    (Compact.bin (FixedCompactProbeBudgetCm.fuel q.N)) (Arena.tally (FixedCompactProbeBudgetCm.fuel q.N))

private theorem bundle_exec (q : ProbePlanNumbersCm.Query) :
    ∃ work, bundle.Exec (start q)
      (bank (geo q) (saved q) [] (TreeIO.tape (ProbePlanNumbersCm.input q)) [.bit true] [] [] []) work := by
  let x := geo q
  let y := saved q
  let a := bank x y [] [] [] [] [] []
  let b := bank x y x [] [] [] [] []
  let c := bank x y x y [] [] [] []
  let d := bank x y [] (x ++ y) [] [] [] []
  let f := bank x y [] (TreeIO.tape (ProbePlanNumbersCm.input q)) [.bit true] [] [] []
  have left : copyGeo.Exec a b (3*x.length+4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by intro i z; cases i <;> first | rfl | exact (z rfl).elim)
  have right : copyPlan.Exec b c (3*y.length+4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by intro i z; cases i <;> first | rfl | exact (z rfl).elim)
  have joined := cat.subrun (Wire.Cat.exec x y) (m := c) (s := d)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i z; cases i <;> first | rfl | cases z)
  have framed : TreeIO.tape (ProbePlanNumbersCm.input q) = .bit false :: x ++ y := by
    simp [ProbePlanNumbersCm.input, geo, saved, x, y, TreeIO.tape, TreeIO.word, bits]
  have ready := Order.Control.exec frame d f (by intro i; cases i <;> first | rfl | exact framed.symm)
  exact ⟨_, ((left.seq right).seq joined).seq ready⟩

theorem exec (q : ProbePlanNumbersCm.Query) : ∃ work, block.Exec (start q) (finish q) work := by
  let x := geo q
  let p := saved q
  let view := bank x p [] (TreeIO.tape (ProbePlanNumbersCm.input q)) [.bit true] [] [] []
  let converted := bank x p [] (TreeIO.tape (ProbePlanNumbersCm.output q)) [.bit true] [] [] []
  let data := bank x p [] (TreeIO.tape (ProbePlanNumbersCm.output q)) [] [] [] []
  obtain ⟨_, paired⟩ := bundle_exec q
  have n := numeric.subrun (ProbePlanNumbersCm.exec q) (m := view) (s := converted)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have clear : (Block.clear .flag).Exec converted data 3 :=
    Block.clear_exec (a := [.bit true]) _ rfl rfl (by
      intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  obtain ⟨_, ready⟩ := ProbePreparationPortsCm.exec q.N (ProbePlanNumbersCm.degree q)
    (ProbePlanNumbersCm.probeWidth q) (FixedCompactProbeBudgetCm.fuel q.N)
  have mounted := ports.subrun ready (m := data) (s := finish q)
    (by rintro (i | u); cases i <;> rfl; cases u; rfl)
    (by rintro (i | u); cases i <;> rfl; cases u; rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  exact ⟨_, ((paired.seq n).seq clear).seq mounted⟩

end ProbeSourceMountCm

#print axioms ProbeSourceMountCm.exec
