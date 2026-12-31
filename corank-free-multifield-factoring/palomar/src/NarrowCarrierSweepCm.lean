/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedBandCarrierScreenCm
public import NarrowCarrierArchiveFramesCm
public import BitTapePackWire
import all BitTapePackWire

public section

/-! Use one immutable field request with every framed rational census
entry. The screen sees one short record and the current fair suffix. -/
noncomputable section
namespace NarrowCarrierSweepCm

open BitTape BitXCode BitYCost BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open TreeIO (tape state)

set_option maxRecDepth 32500
set_option maxHeartbeats 5800000

abbrev Tape := Walk.Port ⊕ Bool

@[expose] def bank (m : Store Walk.Port Cell) (template : T) (scratch : List Cell) : Store Tape Cell :=
  Sum.elim m (fun i=>if i then scratch else tape template)

@[expose] def idle (input : List Cell) (template : T) (output : List Cell) : Store Tape Cell :=
  bank (Walk.bank input [] output [] []) template []

private def read := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

private def evalPort : Pair.Port → Tape
  | .x => .inl .ctx
  | .arg => .inl .tmp
  | .first => .inr true
  | .second => .inl .flag

private def eval := injection evalPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

private def catPort : Once.Port → Tape
  | .x => .inl .ctx
  | .out => .inl .out

private def cat := injection catPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

private def copy := Block.copy (.inr false : Tape) (.inl .ctx) (by nofun)

private def exchange : T :=
  .pair ((T.arg.snd.mk T.arg.fst).mk (.literal (.bit true))) .nil

private theorem swapped (x y : T) :
    Call exchange (.pair x y) (.pair (.pair y x) (.bit true)) 12 :=
  Call.body (((Within.arg.right.mk Within.arg.left).mk Within.literal).mono (by decide))

def lap (screen : Draw.Block Pair.Port) :=
  (((copy.seq (read.subcall Walk.beginBlock)).seq (eval.subcall (TreeIO.body exchange))).draw.seq
    (eval.drawSub screen)).seq (cat.subcall Wire.Cat.block).draw

@[expose] def source : Tape := .inl .src

def block (screen : Draw.Block Pair.Port) := (lap screen).again source

def fee (x template y : T) (work : ℕ) :=
  3*(tape template).length+4+1+(2*TreeIO.width x+2)+1+
    TreeIO.bill exchange (.pair x template) (.pair template x) true 12+1+
    work+1+(2*(tape y).length+2)

theorem row {screen : Draw.Block Pair.Port} {x template y : T} {coins : List Bool} {work : ℕ}
    (ran : screen.Exec (state (.pair template x) true) (state y false) coins work)
    (rest reverse : List Cell) :
    (lap screen).Exec (idle (segment x++rest) template reverse)
      (idle rest template (tape y++reverse)) coins (fee x template y work) := by
  let prep := bank (Walk.place (segment x++rest) template reverse) template []
  let loaded := bank (Walk.bank rest (tape (.pair x template)) reverse [] [.bit true]) template []
  let armed := bank (Walk.bank rest (tape (.pair template x)) reverse [] [.bit true]) template []
  let finished := bank (Walk.bank rest (tape y) reverse [] []) template []
  have copied : copy.Exec (idle (segment x++rest) template reverse) prep (3*(tape template).length+4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro (i|_) h
      · cases i <;> first | rfl | exact (h rfl).elim
      · rfl)
  have ready := read.subrun (Walk.begin_run x template rest reverse) (m:=prep) (s:=loaded)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · have bad := h.symm.trans (read.forward i (.inl i) rfl)
        cases bad
      · rfl)
  have order := eval.subrun (TreeIO.one (swapped x template)) (m:=loaded) (s:=armed)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by
      rintro (i|i) h
      · cases i <;> try rfl
        have bad := h.symm.trans (eval.forward .x (.inl .ctx) rfl)
        cases bad
      · cases i <;> rfl)
  have checked := eval.drawRun ran (m:=armed) (s:=finished)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by
      rintro (i|i) h
      · cases i <;> try rfl
        · have bad := h.symm.trans (eval.forward .x (.inl .ctx) rfl)
          cases bad
        · have bad := h.symm.trans (eval.forward .second (.inl .flag) rfl)
          cases bad
      · cases i <;> rfl)
  have saved := cat.subrun (Wire.Cat.exec (tape y) reverse) (m:=finished)
    (s:=idle rest template (tape y++reverse))
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by
      rintro (i|i) h
      · cases i <;> try rfl
        · have bad := h.symm.trans (cat.forward .x (.inl .ctx) rfl)
          cases bad
        · have bad := h.symm.trans (cat.forward .out (.inl .out) rfl)
          cases bad
      · rfl)
  simpa only [lap,fee,List.nil_append,List.append_nil,Nat.add_assoc] using
    (((copied.seq ready).seq order).draw.seq checked).seq saved.draw

inductive Trace (screen : Draw.Block Pair.Port) (template : T) :
    List T → List T → Stream → List Bool → ℕ → Prop
  | done (w : Stream) : Trace screen template [] [] w [] 0
  | next {x y : T} {xs ys : List T} {w : Stream} {coins later : List Bool} {work rest : ℕ}
    (ran : screen.Exec (state (.pair template x) true) (state y false) coins work)
    (fair : Draw.Covers w 0 coins)
    (tail : Trace screen template xs ys (Fair.drop coins.length w) later rest) :
    Trace screen template (x::xs) (y::ys) w (coins++later) (fee x template y work+2+rest)

theorem reached {screen : Draw.Block Pair.Port} {template : T}
    {xs ys : List T} {w : Stream} {coins : List Bool} {work : ℕ}
    (trace : Trace screen template xs ys w coins work) (prior : List Cell) :
    (block screen).Exec (idle (batch id xs) template prior)
      (idle [] template (FieldArchiveDecodeCm.archive ys.reverse++prior)) coins (work+1) ∧
      Draw.Covers w 0 coins := by
  have ran (prior : List Cell) : (lap screen).Travel source (idle (batch id xs) template prior)
      (idle [] template (FieldArchiveDecodeCm.archive ys.reverse++prior)) coins work ∧
      Draw.Covers w 0 coins := by
    induction trace generalizing prior with
    | done => exact ⟨Draw.Runs.refl _ _,by simp [Draw.Covers]⟩
    | @next x y xs ys w coins later work rest ran fair tail ih =>
      have head := (row ran (batch id xs) prior).travel (i:=source) (by
        simp only [idle,bank,source,Sum.elim_inl,Walk.bank,Packing.segment]
        cases x <;> simp [tape,TreeIO.word,bits])
      have rest := ih (tape y++prior)
      have time : Draw.Covers w (0+coins.length) later := by
        simpa only [Nat.zero_add,Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp rest.2)
      exact ⟨by simpa only [batch,List.flatMap_cons,id_eq,FieldArchiveDecodeCm.archive,List.reverse_cons,
        List.flatMap_append,List.flatMap_nil,List.append_nil,List.append_assoc]
        using head.trans rest.1, Draw.covers_append.mpr ⟨fair,time⟩⟩
  exact ⟨(ran prior).1.exit rfl,(ran prior).2⟩

end NarrowCarrierSweepCm

#print axioms NarrowCarrierSweepCm.reached
