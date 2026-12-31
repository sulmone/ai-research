/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddCertificateCommitCm
import all NarrowOddHitSelectCm
import all NarrowOddCertificateCommitCm

public section

/-! Keep the measured need beside the reached source throughout the
chronological hit scan. The certificate count test consumes the exact
found count from this scan. -/
noncomputable section
namespace NarrowOddLiveCommitCm

open BitTape BitXCode BitYCost BitTape.Packing
open BitTape.Packing.Walk (cells)
open BandArchiveRationalParityCm (Archive)
open BandShellRequestsCm (Request input)
open NarrowOddHitSelectCm (Context Visit required after selected keepList final stream)
open NarrowOddSourceNeedCm (initial terms)
open TreeIO (tape width)

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8200000

@[expose] def header (source : Archive) (wanted : ℕ) (s : Context) : T :=
  .pair source.tree (.pair (num wanted) s.tree)

@[expose] def start (s : Request) : Context := ⟨(initial s).need,0⟩

private def installBody : T :=
  let sender := T.outer.fst.snd
  let data := T.arg.fst
  sender.mk (data.snd.mk (data.fst.mk (.literal (num 0))))

private def initBody : T :=
  (T.app (.lam installBody) (T.app (.literal NarrowOddSourceNeedCm.program) .arg)).mk
    (.literal (.bit false))

def initProgram : T := .pair initBody .nil

@[expose] def initVisits (s : Request) (W : ℕ) := NarrowOddSourceNeedCm.visits s W+50

theorem initialized (s : Request) (W : ℕ) (fits : ∀ e∈terms s,e.1.size≤W) :
    Call initProgram (input s)
      (.pair (header s.archive (initial s).count (start s)) (.bit false)) (initVisits s W) := by
  apply Call.body
  let e := TreeIO.frame initBody (input s) .nil
  let data := T.pair (initial s).tree (.bit false)
  let inside := TreeIO.frame installBody data e
  have raw : Within .arg e (input s) 2 := .arg
  have need := (NarrowOddSourceNeedCm.counted s W fits).run Within.literal raw
  have x : Within .arg inside data 2 := .arg
  have source : Within T.outer.fst.snd inside s.archive.tree 5 :=
    Within.outer.left.right
  have installed := source.mk (x.left.right.mk (x.left.left.mk (Within.literal (y:=num 0))))
  exact ((Within.app Within.lam need installed).mk (Within.literal (y:=.bit false))).mono
    (by unfold initVisits; omega)

private def retainBody : T :=
  let saved := T.outer.fst.snd
  let result := T.arg.fst
  (result.fst.mk (saved.fst.mk (saved.snd.fst.mk result.snd))).mk T.arg.snd

private def scanBody : T :=
  .app (.lam retainBody) (T.app (.literal NarrowOddHitSelectCm.program)
    (T.arg.fst.mk T.arg.snd.snd.snd))

def scanProgram : T := .pair scanBody .nil

@[expose] def scanVisits (v : Visit) := NarrowOddHitSelectCm.visits v+60

theorem matched (source : Archive) (wanted : ℕ) (v : Visit) :
    Call scanProgram (.pair v.source.tree (header source wanted v.before))
      (.pair (.pair (cells (selected v.before v.source))
        (header source wanted (after v.before v.source))) (.bit false)) (scanVisits v) := by
  apply Call.body
  let raw := T.pair v.source.tree (header source wanted v.before)
  let e := TreeIO.frame scanBody raw .nil
  let result := T.pair (.pair (cells (selected v.before v.source))
    (after v.before v.source).tree) (.bit false)
  let inside := TreeIO.frame retainBody result e
  have x : Within .arg e raw 2 := .arg
  have original := (NarrowOddHitSelectCm.counted v).run Within.literal
    (x.left.mk x.right.right.right)
  have saved : Within T.outer.fst.snd inside (header source wanted v.before) 5 :=
    Within.outer.left.right
  have reply : Within .arg inside result 2 := .arg
  exact (Within.app Within.lam original
    ((reply.left.left.mk (saved.left.mk (saved.right.left.mk reply.left.right))).mk reply.right)).mono
    (by unfold scanVisits; omega)

@[expose] def ScanFits (M : ℕ) (source : Archive) (wanted : ℕ) : Context → List Archive → Prop
  | _,[] => True
  | s,a::tail =>
    scanVisits ⟨a,s⟩≤M ∧ width a.tree≤M ∧ width (header source wanted s)≤M ∧
      width (header source wanted (after s a))≤M ∧
      (selected s a).length≤M ∧ ScanFits M source wanted (after s a) tail

private theorem rounds (M : ℕ) (source : Archive) (wanted : ℕ) (s : Context)
    (hits : List Archive) (fits : ScanFits M source wanted s hits) :
    Walk.Rounds scanProgram M (stream hits) (header source wanted s)
      (stream (keepList s hits)) (header source wanted (final s hits)) hits.length := by
  induction hits generalizing s with
  | nil => exact .stop _
  | cons a tail ih =>
    obtain ⟨work,raw,prior,next,out,rest⟩ := fits
    have one : Walk.Step scanProgram M a.tree (header source wanted s)
        (selected s a) (header source wanted (after s a)) :=
      ⟨_,matched source wanted ⟨a,s⟩,work,raw,prior,next,out⟩
    have run := Walk.Rounds.step one (ih (after s a) rest)
    by_cases needed : required s a.parent
    · simpa only [stream,batch,List.length_cons,List.flatMap_cons,keepList,final,selected,ite_eq_left needed]
        using run
    · simpa only [stream,batch,List.length_cons,List.flatMap_cons,keepList,final,selected,ite_eq_right needed,
        List.nil_append] using run

private def prepareBody : T :=
  (T.arg.snd.fst.mk (T.arg.snd.snd.snd.mk (T.arg.fst.mk (.literal .nil)))).mk
    (.literal (.bit false))

def prepareProgram : T := .pair prepareBody .nil

theorem prepared (source : Archive) (wanted : ℕ) (s : Context) :
    Call prepareProgram (header source wanted s)
      (.pair (NarrowOddCertificateCommitCm.context source wanted s.count []) (.bit false)) 24 := by
  apply Call.body
  let e := TreeIO.frame prepareBody (header source wanted s) .nil
  have a : Within .arg e (header source wanted s) 2 := .arg
  exact ((a.right.left.mk (a.right.right.right.mk (a.left.mk
    (Within.literal (y:=T.nil))))).mk (Within.literal (y:=.bit false))).mono (by decide)

private def arm := Order.Control.one
  (fun (_ : View Walk.Port Cell) p=>if p=.flag then .push (.bit true) else .stay)

private def evaluate (p : T) := arm.seq (Walk.evaluator.subcall (TreeIO.body p))

private theorem evaluated (source : List Cell) {p before after : T} {calls : ℕ}
    (ran : Call p before (.pair after (.bit false)) calls) :
    (evaluate p).Exec (Walk.place source before []) (Walk.place source after [])
      (1+1+TreeIO.bill p before after false calls) := by
  let middle := Walk.bank source (tape before) [] [] [.bit true]
  have a : arm.Exec (Walk.place source before []) middle 1 := by
    apply Order.Control.exec
    intro i
    cases i <;> rfl
  have b := Walk.evaluator.subrun (TreeIO.one ran) (m:=middle) (s:=Walk.place source after [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      intro i h
      cases i <;> first | rfl | cases h)
  exact a.seq b

@[expose] def chosen (s : Request) (hits : List Archive) := keepList (start s) hits
@[expose] def found (s : Request) (hits : List Archive) := (final (start s) hits).count
@[expose] def wanted (s : Request) := (initial s).count

def block := ((evaluate initProgram).seq (Walk.block scanProgram)).seq
  ((evaluate prepareProgram).seq NarrowOddCertificateCommitCm.block)

def FeeInit (s : Request) (W : ℕ) := 1+1+TreeIO.bill initProgram (input s)
  (header s.archive (wanted s) (start s)) false (initVisits s W)

def FeePrepare (s : Request) (hits : List Archive) := 1+1+TreeIO.bill prepareProgram
  (header s.archive (wanted s) (final (start s) hits))
  (NarrowOddCertificateCommitCm.context s.archive (wanted s) (found s hits) []) false 24

def price (s : Request) (hits : List Archive) (W M B : ℕ) :=
  (FeeInit s W+1+Walk.price scanProgram M hits.length)+1+
    (FeePrepare s hits+1+NarrowOddCertificateCommitCm.price B s.archive (wanted s) (found s hits)
      (chosen s hits))

theorem reached (s : Request) (hits : List Archive) (W M B : ℕ)
    (fitPrime : ∀ e∈terms s,e.1.size≤W)
    (fitScan : ScanFits M s.archive (wanted s) (start s) hits)
    (fitCommit : NarrowOddCertificateCommitCm.CollectFits B s.archive (wanted s) (found s hits) [] (chosen s hits)) :
    block.Exec (Walk.place (stream hits) (input s) [])
      (Walk.place [] (NarrowOddCertificateCommitCm.selectedTree s.archive (chosen s hits) (wanted s) (found s hits)) [])
      (price s hits W M B) := by
  have a := evaluated (stream hits) (initialized s W fitPrime)
  have b := (rounds M s.archive (wanted s) (start s) hits fitScan).exec
  have c := evaluated (stream (chosen s hits)) (prepared s.archive (wanted s) (final (start s) hits))
  have d := NarrowOddCertificateCommitCm.reached B s.archive (wanted s) (found s hits) (chosen s hits) fitCommit
  exact (a.seq b).seq (c.seq d)

theorem count_selected (s : Request) (hits : List Archive) :
    found s hits=(chosen s hits).length := by
  simpa only [found,chosen,start,Nat.zero_add] using NarrowOddHitSelectCm.count (start s) hits

theorem covered (s : Request) (hits : List Archive)
    (bounded : ∀ pe∈s.archive.algebraic.factors,pe.1 ≤ s.upper)
    (available : ∀ p∈NarrowOddShellParityCm.odd s.lower s.archive,p∈hits.map Archive.parent) :
    ((chosen s hits).map Archive.parent).toFinset=NarrowOddShellParityCm.odd s.lower s.archive ∧
      wanted s=found s hits := by
  have keys : ∀ p,required (start s) p↔p∈NarrowOddShellParityCm.odd s.lower s.archive :=
    fun p=>NarrowOddSourceNeedCm.keys s bounded p
  obtain ⟨same,checked⟩ := NarrowOddHitSelectCm.complete (start s) hits _ keys available
  rw [show (start s).count=0 from rfl,Nat.zero_add] at checked
  exact ⟨same,(NarrowOddSourceNeedCm.measured s bounded).trans checked.symm⟩

end NarrowOddLiveCommitCm

#print axioms NarrowOddLiveCommitCm.reached
#print axioms NarrowOddLiveCommitCm.covered
