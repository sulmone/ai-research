/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddSourceNeedCm
public import PrivateCompletionDictionaryCm

public section

/-! Commit one source and its selected archive frames using the
measured need and match counts. An empty successful bulk list still
publishes the original rational source as a singleton certificate. -/
noncomputable section
namespace NarrowOddCertificateCommitCm

open BitTape BitXCode BitYCost BitTape.Packing
open BitTape.Packing.Walk (cells)
open BandArchiveRationalParityCm (Archive)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (record)
open BitYPrivate (listTree)
open TreeIO (width tape)

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 9300000
set_option synthInstance.maxSize 175000

def certificate (source : Archive) (selected : List Archive) : Certificate :=
  (source.parent,listTree Archive.tree (source::selected))

def selectedTree (source : Archive) (selected : List Archive) (wanted received : ℕ) : T :=
  if wanted=received then record (certificate source selected) else .nil

def context (source : Archive) (wanted received : ℕ) (reverseBulk : List Archive) : T :=
  .pair (num wanted) (.pair (num received) (.pair source.tree (listTree Archive.tree reverseBulk)))

private def pushBody : T :=
  let c := T.arg.snd
  let s := c.snd.snd
  let after := c.fst.mk (c.snd.fst.mk (s.fst.mk (T.arg.fst.mk s.snd)))
  ((T.literal .nil).mk after).mk (.literal (.bit false))

def collectProgram : T := .pair pushBody .nil

private theorem pushed (source a : Archive) (wanted received : ℕ) (rev : List Archive) :
    Call collectProgram (.pair a.tree (context source wanted received rev))
      (.pair (.pair (cells []) (context source wanted received (a::rev))) (.bit false)) 80 := by
  apply Call.body
  let e := TreeIO.frame pushBody (.pair a.tree (context source wanted received rev)) .nil
  have x : Within .arg e (.pair a.tree (context source wanted received rev)) 2 := .arg
  have s := x.right.right.right
  have saved := x.right.left.mk (x.right.right.left.mk (s.left.mk (x.left.mk s.right)))
  exact (((Within.literal (y:=T.nil)).mk saved).mk (Within.literal (y:=T.bit false))).mono (by decide)

private def raw := T.arg.fst
private def accumulated := T.arg.snd
private def reverseBody : T :=
  .branch raw accumulated (.app .self (raw.snd.mk (raw.fst.mk accumulated)))

private theorem reverse_run (xs ys : List Archive) (cap : T) :
    Within reverseBody (TreeIO.frame reverseBody
      (.pair (listTree Archive.tree xs) (listTree Archive.tree ys)) cap)
      (listTree Archive.tree (xs.reverse++ys)) (30*xs.length+10) := by
  induction xs generalizing ys with
  | nil=>exact (Within.arg.left.no Within.arg.right).mono (by decide)
  | cons a rest ih=>
    let e := TreeIO.frame reverseBody
      (.pair (listTree Archive.tree (a::rest)) (listTree Archive.tree ys)) cap
    have x : Within .arg e (.pair (listTree Archive.tree (a::rest)) (listTree Archive.tree ys)) 2 := .arg
    have called := Within.app Within.self (x.left.right.mk (x.left.left.mk x.right)) (ih (a::ys))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (x.left.yes called).mono (by omega)

private def compare := T.app (T.app eqCode T.arg.fst) T.arg.snd.fst
private def source := T.arg.snd.snd.fst
private def back := T.app (.lam reverseBody) (T.arg.snd.snd.snd.mk (.literal .nil))
private def publish := (source.fst.snd.snd.snd.fst.mk (source.mk back))
private def commitBody : T :=
  (T.branch compare (.literal .nil) publish).mk (.literal (.bit false))

def commitProgram : T := .pair commitBody .nil

@[expose] def visits (_source : Archive) (wanted received : ℕ) (selected : List Archive) :=
  76*min wanted.size received.size+30*selected.length+220

theorem counted (source : Archive) (wanted received : ℕ) (selected : List Archive) :
    Call commitProgram (context source wanted received selected.reverse)
      (.pair (selectedTree source selected wanted received) (.bit false))
      (visits source wanted received selected) := by
  apply Call.body
  let e := TreeIO.frame commitBody (context source wanted received selected.reverse) .nil
  have x : Within .arg e (context source wanted received selected.reverse) 2 := .arg
  have equality := BitYPre.eq_apply x.left x.right.left
  have raw : Within NarrowOddCertificateCommitCm.source e source.tree 5 := x.right.right.left
  by_cases h : wanted=received
  · rw [decide_eq_true h] at equality
    have reversed := reverse_run selected.reverse [] e
    rw [List.reverse_reverse,List.append_nil,List.length_reverse] at reversed
    have list := Within.app Within.lam (x.right.right.right.mk Within.literal) reversed
    have out := raw.left.right.right.right.left.mk (raw.mk list)
    have branch := (equality.yes (a:=.literal .nil) out).mk (Within.literal (y:=T.bit false))
    have same : selectedTree source selected wanted received=
        .pair (num source.parent) (listTree Archive.tree (source::selected)) := by
      unfold selectedTree record certificate
      rw [ite_eq_left h]
    rw [same]
    exact branch.mono (by unfold visits; omega)
  · rw [decide_eq_false h] at equality
    have stop := (equality.no (b:=publish) (Within.literal (y:=T.nil))).mk (Within.literal (y:=T.bit false))
    rw [selectedTree,ite_eq_right h]
    exact stop.mono (by unfold visits; omega)

def CollectFits (M : ℕ) (source : Archive) (wanted received : ℕ) :
    List Archive→List Archive→Prop
  | _,[]=>True
  | rev,a::rest=>80≤M ∧ width a.tree≤M ∧ width (context source wanted received rev)≤M ∧
      width (context source wanted received (a::rev))≤M ∧ CollectFits M source wanted received (a::rev) rest

private theorem collect (M : ℕ) (source : Archive) (wanted received : ℕ) (selected rev : List Archive)
    (fit : CollectFits M source wanted received rev selected) :
    Walk.Rounds collectProgram M (batch Archive.tree selected) (context source wanted received rev) []
      (context source wanted received (selected.reverse++rev)) selected.length := by
  induction selected generalizing rev with
  | nil=>exact .stop _
  | cons a rest ih=>
    obtain ⟨work,wide,old,next,later⟩ := fit
    have one : Walk.Step collectProgram M a.tree (context source wanted received rev) []
        (context source wanted received (a::rev)) :=
      ⟨80,pushed source a wanted received rev,work,wide,old,next,Nat.zero_le _⟩
    have ran := Walk.Rounds.step one (ih (a::rev) later)
    simpa only [batch,List.flatMap_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.nil_append,List.length_cons] using ran

private def arm := Order.Control.one (fun (_ : View Walk.Port Cell) p=>if p=.flag then .push (.bit true) else .stay)

def block := (Walk.block collectProgram).seq (arm.seq (Walk.evaluator.subcall (TreeIO.body commitProgram)))

def price (M : ℕ) (source : Archive) (wanted received : ℕ) (selected : List Archive) :=
  Walk.price collectProgram M selected.length+1+1+1+
    TreeIO.bill commitProgram (context source wanted received selected.reverse)
      (selectedTree source selected wanted received) false (visits source wanted received selected)

theorem reached (M : ℕ) (source : Archive) (wanted received : ℕ) (selected : List Archive)
    (fit : CollectFits M source wanted received [] selected) :
    block.Exec (Walk.place (batch Archive.tree selected) (context source wanted received []) [])
      (Walk.place [] (selectedTree source selected wanted received) [])
      (price M source wanted received selected) := by
  let ctx := context source wanted received selected.reverse
  let armed := Walk.bank [] (tape ctx) [] [] [.bit true]
  have c := (collect M source wanted received selected [] fit).exec
  rw [List.append_nil] at c
  have set : arm.Exec (Walk.place [] ctx []) armed 1 := by
    apply Order.Control.exec
    intro p
    cases p <;> rfl
  have done := Walk.evaluator.subrun (TreeIO.one (counted source wanted received selected))
    (m:=armed) (s:=Walk.place [] (selectedTree source selected wanted received) [])
    (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl) (by
      intro p off
      cases p <;> first | rfl | cases off)
  simpa only [block,price,Nat.add_assoc] using c.seq (set.seq done)

theorem committed (M : ℕ) (source : Archive) (wanted : ℕ) (selected : List Archive)
    (fit : CollectFits M source wanted wanted [] selected) :
    block.Exec (Walk.place (batch Archive.tree selected) (context source wanted wanted []) [])
      (Walk.place [] (record (certificate source selected)) []) (price M source wanted wanted selected) := by
  have run := reached M source wanted wanted selected fit
  rw [selectedTree,ite_eq_left (show wanted=wanted from rfl)] at run
  exact run

theorem empty_bulk (M : ℕ) (source : Archive) :
    block.Exec (Walk.place [] (context source 0 0 []) [])
      (Walk.place [] (record (certificate source [])) []) (price M source 0 0 []) :=
  committed M source 0 [] trivial

end NarrowOddCertificateCommitCm

#print axioms NarrowOddCertificateCommitCm.reached
#print axioms NarrowOddCertificateCommitCm.committed
#print axioms NarrowOddCertificateCommitCm.empty_bulk
