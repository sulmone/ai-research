/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactCandidateBitsCm
public import CompactFinalCheckCm
public import BitTapePrivateRawPair
import all BitTapePrivateRawPair

public section

/-! Preserve the original modulus across a candidate run and validate
the actual final buffer on the original Compact registers. -/
noncomputable section
namespace CompactCandidateGuardCm

open BitTape
open ExpandedRadixRecoveryCm (injection)

set_option maxRecDepth 32000
set_option maxHeartbeats 5900000

abbrev Tape := Compact.Stack ⊕ Unit
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (s : Store Compact.Stack Cell) (original : List Cell) : Store Tape Cell := Sum.elim s (fun _=>original)
@[expose] def modulus (s : Store Compact.Stack Cell) (saved : List Cell) : Store Compact.Stack Cell
  | .x=>saved
  | i=>s i

private def main := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def remember := Block.copy (.inl .x : Tape) (.inr ()) (by nofun)
private def clear := Block.clear (.inl .x : Tape)
private def move := Block.move (.inr () : Tape) (.inl .x) (by nofun)
def restore := clear.seq move

def core (P : Draw.Block Compact.Stack) := ((remember.draw.seq (main.drawSub P)).seq restore.draw)
def sanitized (P : Draw.Block Compact.Stack) := BitTape.Private.hide (core P)
def block (P : Draw.Block Compact.Stack) := ((sanitized P).seq CompactCandidateBitsCm.block.draw).seq
  CompactFinalCheckCm.block.draw

theorem restored (s : Store Compact.Stack Cell) (saved : List Cell) :
    restore.Exec (bank s saved) (bank (modulus s saved) []) ((s .x).length+2+1+(4*saved.length+7)) := by
  let empty := bank (modulus s []) saved
  have a : clear.Exec (bank s saved) empty ((s .x).length+2) :=
    Block.clear_exec (m:=bank s saved) (s:=empty) (a:=s .x) _ rfl rfl (by
      rintro (i|_) off
      · cases i <;> first | rfl | exact (off rfl).elim
      · rfl)
  have b : move.Exec empty (bank (modulus s saved) []) (4*saved.length+7) :=
    Block.move_exec (m:=empty) (s:=bank (modulus s saved) []) (a:=saved) _ _ _ rfl rfl rfl rfl (by
      rintro (i|p) off target
      · cases i <;> first | rfl | exact (target rfl).elim
      · cases p
        exact (off rfl).elim)
  exact a.seq b

theorem reached {P : Draw.Block Compact.Stack} {initial candidate : Store Compact.Stack Cell}
    {coins : List Bool} {work : ℕ} (N : ℕ)
    (original : initial .x=Compact.bin N) (ran : P.Exec initial candidate coins work) :
    let digits := (candidate .d).map CompactCandidateBitsCm.digit
    ∃ paid,(block P).Exec initial (Compact.output N (CompactFinalCheckCm.answer N digits)) coins paid := by
  intro digits
  let saved := Compact.bin N
  let initialSaved := bank initial saved
  let candidateSaved := bank candidate saved
  let clean := modulus candidate saved
  have a : remember.Exec (bank initial []) initialSaved (3*saved.length+4) :=
    Block.copy_exec (m:=bank initial []) (s:=initialSaved) (a:=saved) _ _ _ original rfl rfl (by
      rintro (_|p) off
      · rfl
      · cases p
        exact (off rfl).elim)
  have b := main.drawRun ran (m:=initialSaved) (s:=candidateSaved) (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|_) off
    · cases (off.symm.trans (main.forward i (.inl i) rfl))
    · rfl)
  have wrapped := (a.draw.seq b).seq (restored candidate saved).draw
  have initialBank : bank initial []=Block.fill Unit initial := by
    funext i
    cases i <;> rfl
  have finalBank : bank (modulus candidate saved) []=Block.fill Unit clean := by
    funext i
    cases i <;> rfl
  rw [initialBank,finalBank,List.nil_append,List.append_nil] at wrapped
  have c := BitTape.Private.hide_exec (P:=core P) wrapped
  have sanitize := CompactCandidateBitsCm.reached clean
  have same : CompactCandidateBitsCm.result clean=Compact.setup saved (candidate .j) (candidate .f)
      (candidate .clock) (bits digits) (candidate .flag) := by
    funext i
    cases i <;> rfl
  rw [same] at sanitize
  obtain ⟨_,validated⟩ := CompactFinalCheckCm.reached N (candidate .j) (candidate .f)
    (candidate .clock) (candidate .flag) digits
  exact ⟨_,by simpa only [block,sanitized,List.append_nil] using (c.seq sanitize.draw).seq validated.draw⟩

end CompactCandidateGuardCm

#print axioms CompactCandidateGuardCm.reached
