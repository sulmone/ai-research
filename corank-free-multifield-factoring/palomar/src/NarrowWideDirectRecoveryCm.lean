/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowWideFactorMountCm
public import WideEnumeratedReachedPrefixCm
public import Batteries.Tactic.OpenPrivate
import all NarrowWideFactorMountCm

public section

/-! Connect the direct wide prefix to the factor branch and shared recovery. -/
noncomputable section
namespace NarrowWideDirectRecoveryCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowWideFactorMountCm (wideAt scan found)
open NarrowWideFactorMountCm (recover)
open private stop from NarrowWideFactorMountCm

set_option maxRecDepth 37000
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 160000

abbrev Context := WideEnumeratedReachedPrefixCm.Context
abbrev Direct := WideEnumeratedReachedPrefixCm.Port
abbrev Recover := NarrowWideFactorMountCm.Tape
abbrev Tape := Recover ⊕ Context

@[expose] def bank (recovery : Store Recover Cell) (context : Store Context Cell) : Store Tape Cell :=
  Sum.elim recovery context

@[expose] def directPort : Direct → Tape
  | .inl p=>.inr p
  | .inr p=>.inl (wideAt p)

@[expose] def wide := injection directPort (by
  rintro (i|i) (j|j) same <;> cases same <;> rfl)
@[expose] def recovery := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

def tail := scan.draw.seq (Draw.Block.choose found stop recover)
def block (front : Draw.Block Direct) := (wide.drawSub front).seq (recovery.drawSub tail)
def fixedBlock := block WideEnumeratedReachedPrefixCm.block

theorem after_prefix {front : Draw.Block Direct} {x y : Store Direct Cell}
    {first middle last : Store Recover Cell} {pre post : Store Context Cell}
    {used left : List Bool} {frontWork tailWork : ℕ}
    (prefixRun : front.Exec x y used frontWork)
    (start : ∀ i,x i=bank first pre (directPort i))
    (finish : ∀ i,y i=bank middle post (directPort i))
    (other : ∀ i,wide.fromSlot i=none → bank first pre i=bank middle post i)
    (recovered : tail.Exec middle last left tailWork) :
    (block front).Exec (bank first pre) (bank last post) (used++left) (frontWork+1+tailWork) := by
  have began := wide.drawRun prefixRun start finish other
  have done := recovery.drawRun recovered (m:=bank middle post) (s:=bank last post) (fun _=>rfl) (fun _=>rfl) (by
    rintro (p|_) off
    · cases (off.symm.trans (recovery.forward p (.inl p) rfl))
    · rfl)
  exact began.seq done

theorem found_tail {m out : Store Recover Cell} {scanWork : ℕ}
    (factor : scan.Exec m out scanWork) (hit : found (peek out)=true) :
    ∃ paid, tail.Exec m out [] paid := by
  have idle : stop.Exec out out [] 1 := (Order.Control.exec _ _ _ (fun _=>rfl)).draw
  exact ⟨_,by simpa only [tail,List.nil_append] using
    factor.draw.seq (Draw.Block.choose_yes (D:=recover) hit idle)⟩

theorem no_factor_tail {m out : Store Recover Cell} {u : List Bool} {scanWork work : ℕ}
    (scanned : scan.Exec m m scanWork) (clear : found (peek m)=false)
    (finish : recover.Exec m out u work) :
    tail.Exec m out u (scanWork+1+(work+2)) := by
  simpa only [tail,List.nil_append] using scanned.draw.seq (Draw.Block.choose_no (P:=stop) clear finish)

end NarrowWideDirectRecoveryCm

#print axioms NarrowWideDirectRecoveryCm.after_prefix
#print axioms NarrowWideDirectRecoveryCm.found_tail
#print axioms NarrowWideDirectRecoveryCm.no_factor_tail
