/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GroupedAuxNumeralsCm

public section

/-! Read the grouped geometry and expand the per-address count on
separate tapes. Preserve the original geometry for the reached plan. -/
noncomputable section
namespace GroupedAuxGeometryPortsCm

open BitTape BitXCode
open ExpandedRadixRecoveryCm (injection)
open TreeIO (tape)
open GroupedAuxNumeralsCm (output sizeBlock)
open SetupFromGeometryCm (packet)

set_option maxRecDepth 32500
set_option maxHeartbeats 4600000

inductive Extra where
  | source | decoded | geometry | individualCount | unary
  deriving DecidableEq

instance : Fintype Extra :=
  ⟨{.source,.decoded,.geometry,.individualCount,.unary}, by intro i; cases i <;> simp⟩

abbrev Tape := Pair.Port ⊕ Extra

def bank (p : Store Pair.Port Cell) (source decoded geometry count unary : List Cell) : Store Tape Cell
  | .inl i => p i
  | .inr .source => source
  | .inr .decoded => decoded
  | .inr .geometry => geometry
  | .inr .individualCount => count
  | .inr .unary => unary

private def prep := Block.copy (.inr Extra.source : Tape) (.inr .decoded) (by nofun)
private def clock := Order.Control.one (fun (_ : View Tape Cell) i => match i with
  | .inl .second => .push (.bit true)
  | _ => .stay)
private def reset := Block.clear (.inl Pair.Port.second : Tape)

private def decodePort : Pair.Port → Tape
  | .x => .inr .decoded
  | k => .inl k

private def decode := injection decodePort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

private def splitPort (dst : Extra) : ResidentTreeProjectionCm.Tape → Tape
  | .inl i => .inl i
  | .inr false => .inr .decoded
  | .inr true => .inr dst

private theorem split_inj (dst : Extra) (different : dst≠.decoded) :
    Function.Injective (splitPort dst) := by
  rintro (i|i) (j|j) h
  · cases h; rfl
  · cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> first | rfl | exact (different (Sum.inr.inj h).symm).elim |
      exact (different (Sum.inr.inj h)).elim

private def geometry := injection (splitPort .geometry) (split_inj _ (by decide))
private def individualCount := injection (splitPort .individualCount) (split_inj _ (by decide))

private def sizePort : GroupedAuxNumeralsCm.Tape → Tape
  | .inl .x => .inr .individualCount
  | .inl i => .inl i
  | .inr () => .inr .unary

private def size := injection sizePort (by
  rintro (i|_) (j|_) h
  · cases i <;> cases j <;> cases h <;> rfl
  · cases i <;> cases h
  · cases j <;> cases h
  · rfl)

def block :=
  (((((prep.seq clock).seq (decode.subcall (TreeIO.body GroupedAuxNumeralsCm.program))).seq reset).seq
    (geometry.subcall (ResidentTreeProjectionCm.block [false]))).seq
    (individualCount.subcall (ResidentTreeProjectionCm.block [true]))).seq (size.subcall sizeBlock)

def initial (N n h c : ℕ) : Store Tape Cell :=
  bank RunBandPlanCm.emptyPair (tape (packet N n h c)) [] [] [] []

def settled (N n h c : ℕ) : Store Tape Cell :=
  bank (Pair.setup [] [] (Compact.bin c) []) (tape (packet N n h c)) (tape (output N n h c))
    (tape (output N n h c).left) (tape (num c)) (Arena.tally c)

theorem reached (N n h c : ℕ) : ∃ work, block.Exec (initial N n h c) (settled N n h c) work := by
  let x := tape (packet N n h c)
  let y := output N n h c
  let empty := RunBandPlanCm.emptyPair
  let flag := Pair.setup [] [] [] [.bit true]
  let copied := bank empty x x [] [] []
  let armed := bank flag x x [] [] []
  let decoded := bank flag x (tape y) [] [] []
  let cleared := bank empty x (tape y) [] [] []
  let hasGeometry := bank empty x (tape y) (tape y.left) [] []
  let hasCount := bank empty x (tape y) (tape y.left) (tape y.right) []
  have copyRun : prep.Exec (initial N n h c) copied (3*x.length+4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro (i|i) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim)
  have flagRun : clock.Exec copied armed 1 := by
    apply Order.Control.exec
    rintro (i|i) <;> cases i <;> rfl
  have decodeRun := decode.subrun (GroupedAuxNumeralsCm.computed N n h c)
    (m:=armed) (s:=decoded) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (i|i) off
      · rfl
      · cases i <;> try rfl
        have impossible := off.symm.trans (decode.forward .x (.inr .decoded) rfl)
        cases impossible)
  have resetRun : reset.Exec decoded cleared 3 := Block.clear_exec _ rfl rfl (by
    rintro (i|i) off
    · cases i <;> first | rfl | exact (off rfl).elim
    · cases i <;> rfl)
  have geoRun := geometry.subrun (ResidentTreeProjectionCm.run [false] y)
    (m:=cleared) (s:=hasGeometry)
    (by rintro (i|b) <;> cases ‹_› <;> rfl)
    (by rintro (i|b) <;> cases ‹_› <;> rfl) (by
      rintro (i|i) off
      · rfl
      · cases i <;> try rfl
        have impossible := off.symm.trans (geometry.forward (.inr true) (.inr .geometry) rfl)
        cases impossible)
  have countRun := individualCount.subrun (ResidentTreeProjectionCm.run [true] y)
    (m:=hasGeometry) (s:=hasCount)
    (by rintro (i|b) <;> cases ‹_› <;> rfl)
    (by rintro (i|b) <;> cases ‹_› <;> rfl) (by
      rintro (i|i) off
      · rfl
      · cases i <;> try rfl
        have impossible := off.symm.trans (individualCount.forward (.inr true) (.inr .individualCount) rfl)
        cases impossible)
  obtain ⟨_,tallied⟩ := GroupedAuxNumeralsCm.tally c
  have last := size.subrun tallied (m:=hasCount) (s:=settled N n h c)
    (by rintro (i|_) ; cases i <;> rfl; rfl)
    (by rintro (i|_) ; cases i <;> rfl; rfl) (by
      rintro (i|i) off
      · cases i <;> try rfl
        have impossible := off.symm.trans (size.forward (.inl .first) (.inl .first) rfl)
        cases impossible
      · cases i <;> try rfl
        have impossible := off.symm.trans (size.forward (.inr ()) (.inr .unary) rfl)
        cases impossible)
  exact ⟨_, (((((copyRun.seq flagRun).seq decodeRun).seq resetRun).seq geoRun).seq countRun).seq last⟩

end GroupedAuxGeometryPortsCm

#print axioms GroupedAuxGeometryPortsCm.reached
