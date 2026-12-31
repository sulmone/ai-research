/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowErasureRunCm
public import WideReachedFactorReturnCm
import all WideReachedFactorReturnCm
import all CappedPrivateFirstBandCm
import all CorrectedRuntimeBandQueueCm
import all QualifiedRetainedMainCm
import all AlignedItineraryCm
import all PostPeelSignedArchiveCm

public section

/-! Publish a wide proper divisor through the Compact recovery ports. -/
noncomputable section
namespace NarrowWideFactorMountCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open WideReachedMainErasureCm (certPort)

set_option maxRecDepth 37000
set_option maxHeartbeats 6800000
set_option synthInstance.maxSize 150000

abbrev Wide := WideReachedFactorReturnCm.Source
abbrev Base := NarrowErasureInputsCm.Tape Wide
abbrev Tape := Base ⊕ Walk.Port
abbrev Factor := WideReachedFactorReturnCm.Port

def bank (base : Store Base Cell) (scan : Store Walk.Port Cell) : Store Tape Cell := Sum.elim base scan
@[expose] def wideAt (p : Wide) : Tape := .inl (.inr (.inl p))
@[expose] def tailAt (p : NarrowErasureInputsCm.Base) : Tape := .inl (.inr (.inr p))
@[expose] def compactAt (p : Compact.Stack) : Tape := tailAt (ReachedBandPrivateDriverCm.compactAt p)

@[expose] def factorPort : Factor → Tape
  | .inl p=>wideAt p
  | .inr (.inl (.inl p))=>compactAt p
  | .inr (.inl (.inr .x))=>.inr .ctx
  | .inr (.inl (.inr .arg))=>.inr .tmp
  | .inr (.inl (.inr .first))=>.inr .out
  | .inr (.inl (.inr .second))=>.inr .flag
  | .inr (.inr ())=>.inr .src

private def factor := injection factorPort (by
  rintro (a|((a|a)|⟨⟩)) (b|((b|b)|⟨⟩)) h
  all_goals try cases a
  all_goals try cases b
  all_goals cases h
  all_goals rfl)

@[expose] def base := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
@[expose] def wide := injection wideAt (fun _ _ h=>Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))
private def tail := injection tailAt (fun _ _ h=>Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h)))

def scan := factor.subcall WideReachedFactorReturnCm.block
@[expose] def found (v : View Tape Cell) := v (.inr .ctx) == some (.bit false)
private def stop := (Order.Control.one (fun (_ : View Tape Cell) _=>.stay)).draw
def recover := (base.subcall (NarrowErasureInputsCm.block certPort)).draw.seq
  (tail.drawSub ReachedNarrowDriverCm.fixedBlock)

def block (front : Draw.Block Wide) :=
  ((wide.drawSub front).seq scan.draw).seq (Draw.Block.choose found stop recover)

@[expose] def setCompact (m : Store Base Cell) (c : Store Compact.Stack Cell) : Store Base Cell
  | .inr (.inr (.inr (.inr (.inl (.inr (.inl i))))))=>c i
  | p=>m p

@[expose] def setWide (m : Store Base Cell) (ws : Store Wide Cell) : Store Base Cell
  | .inr (.inl p)=>ws p
  | p=>m p

theorem launched {front : Draw.Block Wide} {ws done : Store Wide Cell} {coins : List Bool} {work : ℕ}
    (ran : front.Exec ws done coins work) (m : Store Base Cell) (s : Store Walk.Port Cell)
    (initial : ∀ p,ws p=m (.inr (.inl p))) :
    (wide.drawSub front).Exec (bank m s) (bank (setWide m done) s) coins work := by
  refine wide.drawRun ran (m:=bank m s) (s:=bank (setWide m done) s) initial (fun _=>rfl) ?_
  rintro ((_ | (p|_))|_) off
  · rfl
  · cases (off.symm.trans (wide.forward p (wideAt p) rfl))
  · rfl
  · rfl

theorem factor_result {front : Draw.Block Wide} {m : Store Base Cell} {ws done : Store Wide Cell}
    {after : Store Tape Cell} {coins : List Bool} {running scanned : ℕ}
    (ran : front.Exec ws done coins running) (initial : ∀ p,ws p=m (.inr (.inl p)))
    (hit : scan.Exec (bank (setWide m done) (Walk.place [] .nil [])) after scanned)
    (returns : found (peek after)=true) :
    ∃ paid, (block front).Exec (bank m (Walk.place [] .nil [])) after coins paid := by
  have started := launched ran m (Walk.place [] .nil []) initial
  have idle : stop.Exec after after [] 1 := (Order.Control.exec _ _ _ (fun _=>rfl)).draw
  have finished := Draw.Block.choose_yes (D:=recover) returns idle
  exact ⟨_,by simpa only [block,List.append_nil] using (started.seq hit.draw).seq finished⟩

theorem recovery_result {front : Draw.Block Wide} {m : Store Base Cell} {ws done : Store Wide Cell}
    {after : Store Tape Cell} {coins tailCoins : List Bool} {running scanned finishing : ℕ}
    (ran : front.Exec ws done coins running) (initial : ∀ p,ws p=m (.inr (.inl p)))
    (probe : scan.Exec (bank (setWide m done) (Walk.place [] .nil []))
      (bank (setWide m done) (Walk.place [] .nil [])) scanned)
    (ranTail : recover.Exec (bank (setWide m done) (Walk.place [] .nil [])) after tailCoins finishing) :
    ∃ paid, (block front).Exec (bank m (Walk.place [] .nil [])) after (coins++tailCoins) paid := by
  have started := launched ran m (Walk.place [] .nil []) initial
  have flag : found (peek (bank (setWide m done) (Walk.place [] .nil [])))=false := rfl
  have finished := Draw.Block.choose_no (P:=stop) flag ranTail
  exact ⟨_,by simpa only [block,List.append_nil] using (started.seq probe.draw).seq finished⟩

private theorem reads (m : Store Base Cell) (ws : Store Wide Cell) (c : Store Compact.Stack Cell)
    (scratch : Store Walk.Port Cell) (same : ∀ i,ws i=m (.inr (.inl i)))
    (actual : ∀ i,c i=bank m scratch (compactAt i)) :
    ∀ p,WideReachedFactorReturnCm.bank ws c scratch p=bank m scratch (factorPort p) := by
  rintro (i|((i|p)|⟨⟩))
  · exact same i
  · exact actual i
  · cases p <;> rfl
  · rfl

theorem scanned_none {N : ℕ} (m : Store Base Cell) (ws : Store Wide Cell) (c : Store Compact.Stack Cell)
    (xs : List (WideReachedQueueArchiveCm.Item N)) (B : ℕ) (fits : WideReachedFactorPickCm.Fits xs B)
    (same : ∀ i,ws i=m (.inr (.inl i)))
    (actual : ∀ i,c i=bank m (Walk.place [] .nil []) (compactAt i))
    (raw : ws WideReachedMainErasureCm.replyPort=(batch WideReachedQueueArchiveCm.Item.raw xs).reverse)
    (none : WideReachedFactorPickCm.first xs=none) :
    scan.Exec (bank m (Walk.place [] .nil [])) (bank m (Walk.place [] .nil []))
      (WideReachedFactorReturnCm.inspectFee xs B+1+3) :=
  factor.subrun (WideReachedFactorReturnCm.none ws c xs B fits raw none)
    (reads m ws c _ same actual) (reads m ws c _ same actual) (fun _ _=>rfl)

theorem scanned_factor {N : ℕ} (m : Store Base Cell) (ws : Store Wide Cell)
    (j f clock : List Cell) (xs : List (WideReachedQueueArchiveCm.Item N)) (B : ℕ)
    (fits : WideReachedFactorPickCm.Fits xs B) (same : ∀ i,ws i=m (.inr (.inl i)))
    (actual : ∀ i,Compact.setup (Compact.bin N) j f clock [] [] i=
      bank m (Walk.place [] .nil []) (compactAt i))
    (raw : ws WideReachedMainErasureCm.replyPort=(batch WideReachedQueueArchiveCm.Item.raw xs).reverse)
    (d : MainFactorPickCm.Proper N) (visible : WideReachedFactorPickCm.first xs=some d) :
    let after := bank (setCompact m (Compact.output N (some d.val)))
      (Walk.place [] (MainFactorPickCm.saved (some d)) [])
    scan.Exec (bank m (Walk.place [] .nil [])) after
      (WideReachedFactorReturnCm.inspectFee xs B+1+(ScheduledPrivateDivisorReturnCm.price N j f clock .nil d.val+2)) ∧
      found (peek after)=true ∧ ∀ p, after (compactAt p)=Compact.output N (some d.val) p := by
  intro after
  have mounted := factor.subrun (WideReachedFactorReturnCm.factor ws j f clock xs B fits raw d visible)
    (m:=bank m (Walk.place [] .nil [])) (s:=after) (reads m ws _ _ same actual)
    (reads _ ws _ _ same (fun _=>rfl)) (by
      rintro (p|i) off
      · rcases p with (_|(_|(_|(_|((_ | (i|_))|_)))))
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · cases (off.symm.trans (factor.forward (.inr (.inl (.inl i))) (compactAt i) rfl))
        · rfl
        · rfl
      · cases i <;> first | rfl | cases (off.symm.trans
          (factor.forward (.inr (.inl (.inr .x))) (.inr .ctx) rfl)))
  exact ⟨mounted,rfl,fun _=>rfl⟩

end NarrowWideFactorMountCm

#print axioms NarrowWideFactorMountCm.scanned_none
#print axioms NarrowWideFactorMountCm.scanned_factor
#print axioms NarrowWideFactorMountCm.factor_result
#print axioms NarrowWideFactorMountCm.recovery_result
