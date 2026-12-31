/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideNarrowHistoryCm
public import PrivateRowChronologyCm
public import ExpandedRadixRecoveryCm
public import CofinalWideUniformHistoryCm

public section

/-! Project the actual signed Wide queue into the same demand format as
the retained Main rows, keeping the original archive for mixed recovery. -/
noncomputable section
namespace CofinalWideUniformDemandAppendCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open TreeIO (tape)

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6900000

abbrev Aux := Unit ⊕ Walk.Port
abbrev Full (I : Type) := I ⊕ Aux

private def tmp {I : Type} : Full I := .inr (.inl ())
private def walkAt {I : Type} (p : Walk.Port) : Full I := .inr (.inr p)

private def walk {I : Type} :=
  injection (I:=Walk.Port) (J:=Full I) walkAt (fun _ _ eq=>Sum.inr.inj (Sum.inr.inj eq))

private def reverseInput {I : Type} :=
  injection (I:=Bool) (J:=Full I) (fun b=>if b then walkAt .src else tmp) (by
    rintro (_|_) (_|_) h <;> first | rfl | cases h)

private def appendAt {I : Type} (ledger : I) :=
  injection (I:=Bool) (J:=Full I) (fun b=>if b then .inl ledger else walkAt .src) (by
    rintro (_|_) (_|_) h <;> first | rfl | cases h)

variable {I : Type} [DecidableEq I]
 
@[expose] def write (m : Store I Cell) (atSlot : I) (cells : List Cell) : Store I Cell :=
  fun i=>if i=atSlot then cells else m i

def copyRaw (source : I) : Block (Full I) := Block.copy (.inl source) tmp (by nofun)

def copyContext (context : I) : Block (Full I) := Block.copy (.inl context) (walkAt .ctx) (by nofun)

def orient : Block (Full I) := reverseInput.subcall PrivateRowChronologyCm.flush

def encode : Block (Full I) := walk.subcall CofinalWideUniformHistoryCm.block

def append (ledger : I) : Block (Full I) := (appendAt ledger).subcall PrivateRowChronologyCm.flush

def clearContext : Block (Full I) := Block.clear (walkAt .ctx)

def inside (_N : ℕ) (source context ledger : I) : Block (Full I) :=
  (((((copyRaw source).seq orient).seq (copyContext context)).seq encode).seq (append ledger)).seq clearContext

def block (N : ℕ) (source context ledger : I) : Block I := BitTape.Mod.Mount.hide (inside N source context ledger)

private def bank (m : Store I Cell) (stack : List Cell) (localStore : Store Walk.Port Cell) :
    Store (Full I) Cell :=
  Sum.elim m (Sum.elim (fun _=>stack) localStore)

private def nilWalk : Store Walk.Port Cell := fun _=>[]

@[expose] def cost {N : ℕ} (lo hi room : ℕ) (rs : List (WideNarrowReceiptCm.Receipt N)) :=
  let bytes := (batch WideNarrowReceiptCm.Receipt.signed rs).length
  let ctx := (tape (BandLowerDependenciesCm.bounds lo hi)).length
  let output := (WideNarrowHistoryCm.output lo hi rs).length
  (3*bytes+4)+1+(bytes+1)+1+(3*ctx+4)+1+
    Walk.price CofinalWideUniformHistoryCm.writer.code (CofinalWideUniformHistoryCm.writer.fee room) rs.length+1+
    (output+1)+1+(ctx+2)

theorem reached {N : ℕ} (lo hi room : ℕ) (rs : List (WideNarrowReceiptCm.Receipt N))
    (source context ledger : I) (m : Store I Cell)
    (raw : m source=(batch WideNarrowReceiptCm.Receipt.signed rs).reverse)
    (sealed : m context=tape (BandLowerDependenciesCm.bounds lo hi))
    (fits : ∀ r∈rs,(WideNarrowHistoryCm.Job.mk lo hi r).room≤room) :
    (block N source context ledger).Exec m
      (write m ledger ((WideNarrowHistoryCm.output lo hi rs).reverse++m ledger)) (cost lo hi room rs) := by
  let bytes := batch WideNarrowReceiptCm.Receipt.signed rs
  let key := BandLowerDependenciesCm.bounds lo hi
  let output := WideNarrowHistoryCm.output lo hi rs
  let placed := write m ledger (output.reverse++m ledger)
  let before := Walk.bank bytes [] [] [] []
  let afterward := Walk.place [] key []
  have start : (copyRaw source).Exec (bank m [] nilWalk) (bank m bytes.reverse nilWalk)
      (3*bytes.length+4) := by
    have ran := Block.copy_exec (.inl source : Full I) tmp (by nofun)
      (m:=bank m [] nilWalk) (s:=bank m bytes.reverse nilWalk) raw rfl rfl
      (by rintro (_|(_|_)) same <;> first | rfl | cases (same rfl))
    simpa only [copyRaw,List.length_reverse] using ran
  have flipped := reverseInput.subrun (PrivateRowChronologyCm.flush_exec bytes [])
    (m:=bank m bytes.reverse nilWalk) (s:=bank m [] before)
    (by rintro (_|_) <;> rfl) (by
      rintro (_|_)
      · rfl
      · change bytes++[] = bytes
        exact List.append_nil _) (by
      rintro (_|(_|p)) off
      · rfl
      · cases (off.symm.trans (reverseInput.forward false _ rfl))
      · cases p
        · cases (off.symm.trans (reverseInput.forward true _ rfl))
        all_goals rfl)
  have orientPaid : orient.Exec (bank m bytes.reverse nilWalk) (bank m [] before) (bytes.length+1) := by
    simpa only [orient,List.append_nil] using flipped
  have contextPaid : (copyContext context).Exec (bank m [] before) (bank m [] (Walk.place bytes key []))
      (3*(tape key).length+4) :=
    Block.copy_exec _ _ _ sealed rfl rfl (by
      rintro (_|(_|p)) off
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim)
  have encoded := walk.subrun (CofinalWideUniformHistoryCm.encoded lo hi room rs fits)
    (m:=bank m [] (Walk.place bytes key [])) (s:=bank m [] (Walk.place output key []))
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(_|p)) off
      · rfl
      · rfl
      · cases (off.symm.trans (walk.forward p _ rfl)))
  have added := (appendAt ledger).subrun (PrivateRowChronologyCm.flush_exec output.reverse (m ledger))
    (m:=bank m [] (Walk.place output key [])) (s:=bank placed [] afterward)
    (by
      rintro (_|_)
      · change output.reverse.reverse=output
        exact List.reverse_reverse _
      · rfl)
    (by
      rintro (_|_)
      · rfl
      · change output.reverse++m ledger=placed ledger
        simp [placed,write])
    (by
      rintro (p|(_|p)) off
      · change m p = placed p
        exact (ite_eq_right (by
          intro same
          subst p
          cases (off.symm.trans ((appendAt ledger).forward true _ rfl)))).symm
      · rfl
      · cases p
        · cases (off.symm.trans ((appendAt ledger).forward false _ rfl))
        all_goals rfl)
  have appendPaid : (append ledger).Exec (bank m [] (Walk.place output key []))
      (bank placed [] afterward) (output.length+1) := by simpa only [append,List.length_reverse] using added
  have cleared : clearContext.Exec (bank placed [] afterward) (bank placed [] nilWalk) ((tape key).length+2) :=
    Block.clear_exec _ rfl rfl (by
      rintro (_|(_|p)) off
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim)
  have all := (((((start.seq orientPaid).seq contextPaid).seq encoded).seq appendPaid).seq cleared)
  have sourceEmpty : bank m [] nilWalk = Block.fill Aux m := by
    funext i
    rcases i with (_|(_|_)) <;> rfl
  have targetEmpty : bank placed [] nilWalk = Block.fill Aux placed := by
    funext i
    rcases i with (_|(_|_)) <;> rfl
  unfold block
  apply BitTape.Mod.Mount.hide_exec
  change (inside N source context ledger).Exec (Block.fill Aux m) (Block.fill Aux placed) _
  rw [←sourceEmpty,←targetEmpty]
  simpa only [inside,cost,encode,bytes,key,output] using all

end CofinalWideUniformDemandAppendCm

#print axioms CofinalWideUniformDemandAppendCm.reached
