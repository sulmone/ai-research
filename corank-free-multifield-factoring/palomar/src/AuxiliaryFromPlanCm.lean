/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalAuxInputCm
public import ResidentTreeProjectionCm
public import ExpandedRadixRecoveryCm

public section

/-! Read the reached saved plan once. Publish the auxiliary geometry,
band compiler input, and probe header on separate physical tapes. -/
noncomputable section
namespace AuxiliaryFromPlanCm

open BitTape BitXCode
open TreeIO (tape state)
open ExpandedRadixRecoveryCm (injection)

set_option maxRecDepth 28000
set_option maxHeartbeats 4500000

inductive Port where
  | saved | decoded | geometry | bands | probe
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.saved,.decoded,.geometry,.bands,.probe}, by intro i; cases i <;> simp⟩

abbrev Tape := Port ⊕ Pair.Port

def bank (src decoded geometry bands probe : List Cell) (scratch : Store Pair.Port Cell) : Store Tape Cell
  | .inl .saved => src
  | .inl .decoded => decoded
  | .inl .geometry => geometry
  | .inl .bands => bands
  | .inl .probe => probe
  | .inr i => scratch i

@[expose] def empty := RunBandPlanCm.emptyPair
private def copy := Block.copy (.inl Port.saved : Tape) (.inl .decoded) (by nofun)
private def clean := Block.clear (.inr Pair.Port.second : Tape)
private def stamp := Order.Control.one (fun (_ : View Tape Cell) i => match i with
  | .inr .second => .push (.bit true)
  | _ => .stay)

private def evalLink : Link Pair.Port Tape where
  toSlot | .x => some (.inl .decoded) | t => some (.inr t)
  fromSlot
    | .inl .decoded => some .x
    | .inr .arg => some .arg
    | .inr .first => some .first
    | .inr .second => some .second
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (p | i) j h
    · cases p <;> cases h; rfl
    · cases i <;> cases h <;> rfl

def decodeWith (program : T) := (((copy.seq stamp).seq (evalLink.subcall (TreeIO.body program))).seq clean)

def decode := decodeWith CofinalAuxInputCm.program

private def projectPort (p : Port) : ResidentTreeProjectionCm.Tape → Tape
  | .inl i => .inr i
  | .inr false => .inl .decoded
  | .inr true => .inl p

private theorem project_injective (p : Port) (different : p ≠ .decoded) :
    Function.Injective (projectPort p) := by
  rintro (i | i) (j | j) h
  · cases h; rfl
  · cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> first | rfl | exact (different (Sum.inl.inj h).symm).elim |
      exact (different (Sum.inl.inj h)).elim

private def geometry := injection (projectPort .geometry) (project_injective _ (by decide))
private def bands := injection (projectPort .bands) (project_injective _ (by decide))
private def probe := injection (projectPort .probe) (project_injective _ (by decide))

def block := (((decode.seq (geometry.subcall (ResidentTreeProjectionCm.block [false,false]))).seq
  (bands.subcall (ResidentTreeProjectionCm.block [false]))).seq
  (probe.subcall (ResidentTreeProjectionCm.block [true])))

def start (p : CofinalAuxInputCm.Plan) := bank (tape (CofinalAuxInputCm.input p)) [] [] [] [] empty

def afterDecode (p : CofinalAuxInputCm.Plan) :=
  bank (tape (CofinalAuxInputCm.input p)) (tape (CofinalAuxInputCm.output p)) [] [] [] empty

def finished (p : CofinalAuxInputCm.Plan) :=
  let out := CofinalAuxInputCm.output p
  bank (tape (CofinalAuxInputCm.input p)) (tape out) (tape out.left.left) (tape out.left) (tape out.right) empty

theorem decoded_with (program input output : T) {work : ℕ}
    (run : (TreeIO.body program).Exec (state input true) (state output true) work) :
    ∃ price, (decodeWith program).Exec (bank (tape input) [] [] [] [] empty)
      (bank (tape input) (tape output) [] [] [] empty) price := by
  let x := tape input
  let y := tape output
  let copied := bank x x [] [] [] empty
  let marked := bank x x [] [] [] (Pair.setup [] [] [] [.bit true])
  let computed := bank x y [] [] [] (Pair.setup [] [] [] [.bit true])
  have installed : copy.Exec (bank x [] [] [] [] empty) copied (3*x.length+4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro (port | names) no
      · cases port <;> first | rfl | exact (no rfl).elim
      · rfl)
  have armed : stamp.Exec copied marked 1 := by
    apply Order.Control.exec
    rintro (port | names)
    · cases port <;> rfl
    · cases names <;> rfl
  have calculation := evalLink.subrun run (m := marked) (s := computed)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (port | i) unused
      · cases port <;> first | rfl | cases unused
      · cases i <;> rfl)
  have wiped : clean.Exec computed (bank x y [] [] [] empty) 3 := Block.clear_exec _ rfl rfl (by
    rintro (port | i) no
    · cases port <;> rfl
    · cases i <;> first | rfl | exact (no rfl).elim)
  exact ⟨_, ((installed.seq armed).seq calculation).seq wiped⟩

theorem decoded (p : CofinalAuxInputCm.Plan) : ∃ work, decode.Exec (start p) (afterDecode p) work :=
  decoded_with _ _ _ (CofinalAuxInputCm.run p)

theorem reached (p : CofinalAuxInputCm.Plan) : ∃ work, block.Exec (start p) (finished p) work := by
  let x := tape (CofinalAuxInputCm.input p)
  let y := CofinalAuxInputCm.output p
  let withGeo := bank x (tape y) (tape y.left.left) [] [] empty
  let withBands := bank x (tape y) (tape y.left.left) (tape y.left) [] empty
  obtain ⟨_, produced⟩ := decoded p
  have geo := geometry.subrun (ResidentTreeProjectionCm.run [false,false] y)
    (m := afterDecode p) (s := withGeo)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (i | _) off
      · cases i <;> try rfl
        have hit := geometry.forward ResidentTreeProjectionCm.result (.inl .geometry) rfl
        rw [hit] at off
        cases off
      · rfl)
  have schedule := bands.subrun (ResidentTreeProjectionCm.run [false] y)
    (m := withGeo) (s := withBands)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (i | _) off
      · cases i <;> try rfl
        have hit := bands.forward ResidentTreeProjectionCm.result (.inl .bands) rfl
        rw [hit] at off
        cases off
      · rfl)
  have prepared := probe.subrun (ResidentTreeProjectionCm.run [true] y)
    (m := withBands) (s := finished p)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (i | _) off
      · cases i <;> try rfl
        have hit := probe.forward ResidentTreeProjectionCm.result (.inl .probe) rfl
        rw [hit] at off
        cases off
      · rfl)
  exact ⟨_, ((produced.seq geo).seq schedule).seq prepared⟩

end AuxiliaryFromPlanCm

#print axioms AuxiliaryFromPlanCm.reached
