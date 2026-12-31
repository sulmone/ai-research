/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RunBandPlanCm

public section

/-! Read one fixed subtree on a copy of the resident tree. -/
noncomputable section
namespace ResidentTreeProjectionCm

open BitTape BitXCode
open TreeIO (tape state width)

abbrev Tape := Pair.Port ⊕ Bool

@[expose] def bank (view : Store Pair.Port Cell) (input output : List Cell) : Store Tape Cell
  | .inl p => view p
  | .inr false => input
  | .inr true => output

@[expose] def source : Tape := .inr false
@[expose] def result : Tape := .inr true
@[expose] def arg : Tape := .inl .x

private def link : Link Pair.Port Tape where
  toSlot p := some (.inl p)
  fromSlot | .inl p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def copy := Block.copy source arg (by nofun)
private def move := Block.move arg result (by nofun)

private def tick (_ : View Tape Cell) : Tape → Cmd Cell
  | .inl .second => .push (.bit true)
  | _ => .stay

def block (path : List Bool) :=
  (((copy.seq (Order.Control.one tick)).seq (link.subcall (TreeIO.body (RunBandPlanCm.select path)))).seq move)

@[expose] def fee (path : List Bool) (x : T) :=
  let y := RunBandPlanCm.follow path x
  3*width x+4 + 1 + 1 + 1 +
    TreeIO.bill (RunBandPlanCm.select path) x y false (RunBandPlanCm.selectFee path) + 1 +
    (4*width y+7)

theorem run (path : List Bool) (x : T) :
    let y := RunBandPlanCm.follow path x
    (block path).Exec (bank RunBandPlanCm.emptyPair (tape x) [])
      (bank RunBandPlanCm.emptyPair (tape x) (tape y)) (fee path x) := by
  intro y
  let copied := bank (state x false) (tape x) []
  let marked := bank (state x true) (tape x) []
  let selected := bank (state y false) (tape x) []
  let done := bank RunBandPlanCm.emptyPair (tape x) (tape y)
  have sourceCopy : copy.Exec (bank RunBandPlanCm.emptyPair (tape x) []) copied (3*width x+4) := by
    simpa only [copy, TreeIO.tape_len] using Block.copy_exec source arg (by nofun)
      (m := bank RunBandPlanCm.emptyPair (tape x) []) (s := copied) (a := tape x)
      rfl rfl rfl (by
        rintro (p | q) off
        · cases p <;> first | rfl | exact (off rfl).elim
        · cases q <;> rfl)
  have armed : (Order.Control.one tick).Exec copied marked 1 := by
    apply Order.Control.exec
    rintro (i | b)
    · cases i <;> rfl
    · cases b <;> rfl
  have project := link.subrun (TreeIO.one (RunBandPlanCm.counted path x)) (m := marked) (s := selected)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | i) h; cases h; cases i <;> rfl)
  have moveOut : move.Exec selected done (4*width y+7) := by
    simpa only [move, TreeIO.tape_len] using Block.move_exec arg result (by nofun)
      (m := selected) (s := done) (a := tape y) rfl rfl rfl rfl (by
        rintro (p | q) off argOff
        · cases p <;> first | rfl | exact (off rfl).elim
        · cases q <;> first | rfl | exact (argOff rfl).elim)
  exact ((sourceCopy.seq armed).seq project).seq moveOut

end ResidentTreeProjectionCm

#print axioms ResidentTreeProjectionCm.run
