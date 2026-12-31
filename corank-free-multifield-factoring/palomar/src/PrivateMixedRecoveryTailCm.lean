/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedRationalTailCm
public import PrivateMixedScalarRecoveryCm
public import ResidentRecipeRecoveryMountCm
public import ReachedCRTOutcomeCloseCm
import all ResidentRecipeRecoveryMountCm
import all ReachedCRTOutcomeCloseCm
import all PrivateMixedSparsePortCm
import all PrivateMixedRationalRunCm
import all PrivateMixedScalarRecoveryCm
import all PrivateMixedRationalTailCm

public section

/-! Run rational recovery first. A reached row enters scalar selection
and ordered field recovery. Other tags return through Compact. -/
noncomputable section
namespace PrivateMixedRecoveryTailCm

open BitTape BitXCode BitTape.Packing
open MainInternalChildLoop (Outcome)
open NativeMixedLedger (Family)
open InitialMainSignedLedgerCm (ReachedRow)
open PostPeelSignedArchiveCm (SignedRow)
open ExpandedRadixRecoveryCm (injection overlay overlay_at overlay_off sub)

set_option maxRecDepth 38000
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 100000

abbrev Live := PrivateMixedSparsePortCm.Port
abbrev Rational := PrivateMixedRationalTailCm.Tape
abbrev Scalar := PrivateMixedScalarRecoveryCm.Finish
abbrev Recipe := ResidentRecipeRecoveryMountCm.Port
abbrev Product := ReachedCRTProductCloseCm.Field
abbrev Close := ReachedCRTOutcomeCloseCm.Tape
abbrev Tape := Live ⊕ (Compact.Stack ⊕ (Rational ⊕ (Scalar ⊕ (Recipe ⊕ Product))))

structure Local where
  compact : Store Compact.Stack Cell
  rational : Store Rational Cell
  scalar : Store Scalar Cell
  recipe : Store Recipe Cell
  product : Store Product Cell

def bank (live : Store Live Cell) (s : Local) : Store Tape Cell
  | .inl i=>live i
  | .inr (.inl i)=>s.compact i
  | .inr (.inr (.inl i))=>s.rational i
  | .inr (.inr (.inr (.inl i)))=>s.scalar i
  | .inr (.inr (.inr (.inr (.inl i))))=>s.recipe i
  | .inr (.inr (.inr (.inr (.inr i))))=>s.product i

@[expose] def compactAt (i : Compact.Stack) : Tape := .inr (.inl i)
private def rationalAt (i : Rational) : Tape := .inr (.inr (.inl i))
private def scalarAt (i : Scalar) : Tape := .inr (.inr (.inr (.inl i)))
private def recipeAt (i : Recipe) : Tape := .inr (.inr (.inr (.inr (.inl i))))
private def productAt (i : Product) : Tape := .inr (.inr (.inr (.inr (.inr i))))

private def rationalPort : Rational→Tape
  | .inl (.inl (.inl i)) => .inl i
  | p=>rationalAt p

private def scalarPort : Scalar→Tape
  | .inl (.inl i) => .inl i
  | p=>scalarAt p

private def recipePort : Recipe→Tape
  | .inr (.inl i)=>.inl i
  | p=>recipeAt p

private def tagAt := rationalAt PrivateMixedRationalResultCm.tagAt
private def publicAt := rationalAt PrivateMixedRationalResultCm.valueAt
private def privateAt := scalarAt PrivateMixedScalarRecoveryCm.privateAt
private def packetsAt := recipeAt ResidentRecipeRecoveryMountCm.packetsAt

private def closePort : Close→Tape
  | .inl (.inl (.inl i))=>compactAt i
  | .inl (.inl (.inr i))=>productAt i
  | .inl (.inr ⟨0,_⟩)=>packetsAt
  | .inl (.inr ⟨1,_⟩)=>publicAt
  | .inl (.inr ⟨2,_⟩)=>privateAt
  | .inr _=>tagAt

private def rationalLink := injection rationalPort (by
  intro a b h
  rcases a with ((i|j)|p)|u <;> rcases b with ((i'|j')|p')|u' <;> cases h <;> rfl)

private def scalarLink := injection scalarPort (by
  intro a b h
  rcases a with (i|p)|q <;> rcases b with (i'|p')|q' <;> cases h <;> rfl)

private def recipeLink := injection recipePort (by
  intro a b h
  rcases a with p|(i|q) <;> rcases b with p'|(i'|q') <;> cases h <;> rfl)

private def closeLink := injection closePort (by
  intro a b h
  rcases a with ((p|f)|s)|u <;> rcases b with ((p'|f')|s')|u'
  all_goals try fin_cases s
  all_goals try fin_cases s'
  all_goals try cases u
  all_goals try cases u'
  all_goals cases h
  all_goals rfl)

private theorem closeAway (i : Live) : closeLink.fromSlot (.inl i)=none := by
  classical
  have absent : ¬ ∃ p, closePort p = .inl i := by
    rintro ⟨((p|f)|s)|u,h⟩
    · cases h
    · cases h
    · fin_cases s <;> cases h
    · cases u; cases h
  simp only [closeLink,injection,dite_eq_right absent]

private def close := closeLink.subcall ReachedCRTOutcomeCloseCm.block
def scalar := scalarLink.subcall PrivateMixedScalarRecoveryCm.block
def rational := rationalLink.subcall PrivateMixedRationalTailCm.block
private def fixedRecipe := recipeLink.subcall ResidentRecipeRecoveryMountCm.fixedBlock
set_option linter.unusedVariables false in
def recipe {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :=
  fixedRecipe
private def rowTag (v : View Tape Cell) := v tagAt == some (.bit true)

private def succeed {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :=
  (scalar.seq (recipe (F:=F) (f:=f) big)).seq close

def block {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :=
  rational.seq (Rational.Branch.choose rowTag (succeed (F:=F) (f:=f) big) close)

def fixedBlock := rational.seq (Rational.Branch.choose rowTag ((scalar.seq fixedRecipe).seq close) close)

theorem block_fixed {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :
    block (F:=F) (f:=f) big=fixedBlock := by rfl

private theorem excluded {I : Type} (l : Link I Tape) (p : Tape) (off : l.fromSlot p=none)
    (i : I) (on : l.toSlot i=some p) : False := by
  rw [l.forward i p on] at off
  cases off

private theorem rationalExec {live : Store Live Cell} (s : Local) {out : Store Rational Cell} {paid : ℕ}
    (ran : PrivateMixedRationalTailCm.block.Exec s.rational out paid)
    (kept : ∀ i, out (PrivateMixedRationalTailCm.livePort i)=live i)
    (bound : ∀ i, s.rational (PrivateMixedRationalTailCm.livePort i)=live i) :
    rational.Exec (bank live s) (bank live {s with rational:=out}) paid := by
  apply rationalLink.subrun ran
  · rintro (((i|p)|q)|u)
    · exact bound i
    · rfl
    · rfl
    · rfl
  · rintro (((i|p)|q)|u)
    · exact kept i
    · rfl
    · rfl
    · rfl
  · intro p off
    rcases p with _|(_|(i|q))
    · rfl
    · rfl
    · rcases i with ((i|p)|q)|u
      · exact (bound i).trans (kept i).symm
      · exact (excluded rationalLink _ off (.inl (.inl (.inr p))) rfl).elim
      · exact (excluded rationalLink _ off (.inl (.inr q)) rfl).elim
      · exact (excluded rationalLink _ off (.inr u) rfl).elim
    · rcases q with _|(_|_) <;> rfl

private theorem scalarExec {live : Store Live Cell} (s : Local) {out : Store Scalar Cell} {paid : ℕ}
    (ran : PrivateMixedScalarRecoveryCm.block.Exec s.scalar out paid)
    (kept : ∀ i, out (.inl (.inl i))=live i)
    (bound : ∀ i, s.scalar (.inl (.inl i))=live i) :
    scalar.Exec (bank live s) (bank live {s with scalar:=out}) paid := by
  apply scalarLink.subrun ran
  · rintro ((i|p)|q)
    · exact bound i
    · rfl
    · rfl
  · rintro ((i|p)|q)
    · exact kept i
    · rfl
    · rfl
  · intro p off
    rcases p with _|(_|(_|(i|q)))
    · rfl
    · rfl
    · rfl
    · rcases i with (i|p)|q
      · exact (bound i).trans (kept i).symm
      · exact (excluded scalarLink _ off (.inl (.inr p)) rfl).elim
      · exact (excluded scalarLink _ off (.inr q) rfl).elim
    · cases q <;> rfl

private theorem recipeExec {N k : ℕ} {F : Family N k} {f : T} (big : 1<N)
    {live : Store Live Cell} (s : Local) {out : Store Recipe Cell} {paid : ℕ}
    (ran : (ResidentRecipeRecoveryMountCm.block (F:=F) (resident:=f) big).Exec s.recipe out paid)
    (kept : ∀ i, out (.inr (.inl i))=live i)
    (bound : ∀ i, s.recipe (.inr (.inl i))=live i) :
    (recipe (F:=F) (f:=f) big).Exec (bank live s) (bank live {s with recipe:=out}) paid := by
  apply recipeLink.subrun ran
  · rintro (p|(i|q))
    · rfl
    · exact bound i
    · rfl
  · rintro (p|(i|q))
    · rfl
    · exact kept i
    · rfl
  · intro p off
    rcases p with _|(_|(_|(_|(i|_))))
    · rfl
    · rfl
    · rfl
    · rfl
    · rcases i with p|(i|q)
      · exact (excluded recipeLink _ off (.inl p) rfl).elim
      · exact (bound i).trans (kept i).symm
      · exact (excluded recipeLink _ off (.inr (.inr q)) rfl).elim
    · rfl

private def sources (s : Local) := ReachedCRTProductCloseCm.sources
  (s.recipe ResidentRecipeRecoveryMountCm.packetsAt) (s.rational PrivateMixedRationalResultCm.valueAt)
  (s.scalar PrivateMixedScalarRecoveryCm.privateAt)

private def closeRead (s : Local) : Store Close Cell :=
  ReachedCRTOutcomeCloseCm.bank (ReachedCRTProductCloseCm.bank s.compact s.product (sources s))
    (s.rational PrivateMixedRationalResultCm.tagAt)

private theorem closeWired (live : Store Live Cell) (s : Local) (i : Close) :
    closeRead s i=bank live s (closePort i) := by
  rcases i with ((p|f)|a)|u
  · rfl
  · rfl
  · fin_cases a <;> rfl
  · cases u; rfl

private theorem close_exec {N : ℕ} {live : Store Live Cell} (s : Local)
    {out : Store Close Cell} {paid : ℕ} {result : Option ℕ}
    (ran : ReachedCRTOutcomeCloseCm.block.Exec (closeRead s) out paid)
    (canonical : ∀ p,out (ReachedCRTOutcomeCloseCm.publicPort p)=Compact.output N result p) :
    ∃ done, close.Exec (bank live s) done paid ∧
      (∀ p, done (compactAt p)=Compact.output N result p) ∧ ∀ i, done (.inl i)=live i := by
  have linked := sub closeLink closePort (fun _=>rfl) ran (m:=bank live s) (closeWired live s)
  let done := overlay closeLink (bank live s) out
  exact ⟨done,linked,fun p=>(overlay_at closeLink (bank live s) out
    (i:=ReachedCRTOutcomeCloseCm.publicPort p) (j:=compactAt p) rfl).trans (canonical p),
    fun i=>overlay_off closeLink (bank live s) out (closeAway i)⟩

private theorem closeReady {N : ℕ} (s : Local) (c : ReachedRecoverStageCm.Scratch)
    (y : Outcome N (ZMod N)) (comp : s.compact=ReachedRecoverStageCm.initial N c)
    (prod : s.product=ReachedCRTProductCloseCm.field N [] [] [])
    (tag : s.rational PrivateMixedRationalResultCm.tagAt=Compact.bin (ReachedRationalPortCm.tagNumber y)) :
    closeRead s=ReachedCRTOutcomeCloseCm.start c (sources s) y := by
  simp only [closeRead,ReachedCRTOutcomeCloseCm.start,ReachedCRTProductCloseCm.start,comp,prod,tag]

structure Windows where
  field : ℕ
  low : ℕ
  high : ℕ
  limit : ℕ

def scalarRoot {N : ℕ} [NeZero N] (start : ZMod N) (rs : List (ReachedRow N)) (reply : Pick.Answer) :=
  SelectedRationalRootsCm.privateRoot start (rs.map fun r=>some r.row.original.scalar) reply

@[expose] def result {N : ℕ} [NeZero N] (A : ℕ) (privateRoot : ZMod N) (ps : List (MultiFieldFoldCm.Packet N)) :
    Outcome N (ZMod N)→Option ℕ
  | .failed=>none
  | .factor d _=>some d
  | .row publicRoot=>MultiFieldFactorCm.result A privateRoot (MultiFieldFoldCm.outcome A ps publicRoot)

def initial {N k : ℕ} (p : PrivateMixedRationalTailCm.Caps) (f : T) (live : Store Live Cell)
    (c : ReachedRecoverStageCm.Scratch) (seed : ZMod N)
    (recipeState : Store Recipe Cell) : Local where
  compact := ReachedRecoverStageCm.initial N c
  rational := PrivateMixedRationalTailCm.start N k p f live
  scalar := PrivateMixedScalarRecoveryCm.waiting
    (PrivateMixedScalarRecoveryCm.bank live (Once.bank (TreeIO.tape (num N.size)) []) []) seed
  recipe := recipeState
  product := ReachedCRTProductCloseCm.field N [] [] []

structure RecipeFit {N k : ℕ} {F : Family N k} {f : T}
    (rs : List (ResidentRecipeQueueCm.Source N k F f)) (M : ℕ) : Prop where
  numeric : ∀ s∈rs, ResidentRecipeQueueCm.weight s≤M
  width : ∀ s∈rs, TreeIO.width (ResidentRecipeQueueCm.message s)≤M ∧ (ResidentRecipeQueueCm.wire s).length≤M
  context : TreeIO.width (ResidentRecipeQueueCm.context N f)≤M

private def tagIsRow {N : ℕ} : Outcome N (ZMod N)→Bool
  | .row _=>true
  | _=>false

private theorem tag_test {N : ℕ} (live : Store Live Cell) (s : Local) (y : Outcome N (ZMod N))
    (tag : s.rational PrivateMixedRationalResultCm.tagAt=Compact.bin (ReachedRationalPortCm.tagNumber y)) :
    rowTag (peek (bank live s))=tagIsRow y := by
  change ((s.rational PrivateMixedRationalResultCm.tagAt).head? == some (.bit true)) = _
  rw [tag]
  cases y
  all_goals simp only [ReachedRationalPortCm.tagNumber,tagIsRow]
  all_goals decide

theorem reached {N k C : ℕ} [NeZero N] (big : 1<N) (F : Family N k) (f : T)
    (p : PrivateMixedRationalTailCm.Caps) (windows : Windows)
    (seed : ZMod N) (A w M : ℕ) (c : ReachedRecoverStageCm.Scratch)
    (source : PrivateRecipeResetPortsCm.Context) (original : List (ReachedRow N))
    (rows : List SignedRow) (reply : Pick.Answer)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (scalarTape : source.prod (.inl (.inl QualifiedRetainedMainCm.outputPort)) =
      (batch (ReachedRow.output windows.field windows.low windows.high) original).reverse)
    (signed : source.prod PrivateMixedLedgersCm.signedPort=(PostPeelSignedArchiveCm.stream rows).reverse)
    (sealed : source.archive=(PostPeelSignedArchiveCm.stream rows).reverse)
    (answer : PrivateMixedSparsePortCm.state source.prod source.sparse [] [.bit true] PrivateMixedSparsePortCm.answerPort =
      Validate.binary w reply)
    (status : PrivateMixedSparsePortCm.state source.prod source.sparse [] [.bit true] PrivateMixedSparsePortCm.statusPort =
      [.bit reply.isSome])
    (ready : BitYFlag.Ready F f C) (rationalFits : PrivateMixedRationalTailCm.Fit p F rows reply)
    (scalarRoom : N.size+2≤windows.limit) (scalarContext : TreeIO.width (num N.size)≤windows.limit)
    (scalarFits : ∀ r∈original, TreeIO.width (r.output windows.field windows.low windows.high)≤windows.limit ∧
      (RetainedScalarViewCm.emitted ⟨N,Nat.zero_lt_of_lt big,windows.field,windows.low,windows.high,r⟩).length≤windows.limit)
    (recipeFits : RecipeFit slots M) :
    let live := PrivateMixedSparsePortCm.state source.prod source.sparse [] [.bit true]
    let recipeState := ResidentRecipeRecoveryMountCm.bank (Walk.place
      (batch ResidentRecipeQueueCm.message slots) (ResidentRecipeQueueCm.context N f) [])
      (ResidentRecipeRecoveryMountCm.stage source (PrivateRecipeQueueBootCm.blank []))
    let base := initial (k:=k) p f live c seed recipeState
    let publicRoot := (PrivateMixedRationalTailCm.eval p F rows reply).1
    let ps := PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) rows reply
    let answer := result A (scalarRoot seed original reply) ps publicRoot
    ∃ out paid, (block (F:=F) (f:=f) big).Exec (bank live base) out paid ∧
      (∀ i, out (compactAt i)=Compact.output N answer i) ∧ (∀ i, out (.inl i)=live i) ∧
      ∀ d, answer=some d → BitXHeap.Safe N d := by
  intro live recipeState base publicRoot ps chosen
  obtain ⟨rat,paidRat,recovered,word,tag,kept⟩ := PrivateMixedRationalTailCm.reached w p F f live rows reply
    signed answer status big ready rationalFits
  have valueTape : rat PrivateMixedRationalResultCm.valueAt=
      Pick.Scalar.num N.size (ReachedRationalPortCm.value publicRoot) := word
  have tagTape : rat PrivateMixedRationalResultCm.tagAt=
      Compact.bin (ReachedRationalPortCm.tagNumber publicRoot) := tag
  let mid : Local := {base with rational:=rat}
  have a := rationalExec base recovered kept (fun _=>rfl)
  have gate := tag_test live mid publicRoot tagTape
  cases actual : publicRoot with
  | failed =>
    have wired := closeReady mid c (.failed : Outcome N (ZMod N)) rfl rfl (by
      change rat PrivateMixedRationalResultCm.tagAt=Compact.bin 0
      simpa only [actual,ReachedRationalPortCm.tagNumber] using tagTape)
    obtain ⟨last,finishCost,closed,ports⟩ := ReachedCRTOutcomeCloseCm.failed_exec N c (sources mid)
    have ran : ReachedCRTOutcomeCloseCm.block.Exec (closeRead mid) last finishCost := by
      rw [wired]
      exact closed
    obtain ⟨out,done,compactProof,stable⟩ := close_exec (live:=live) mid ran ports
    have noRead : rowTag (peek (bank live mid))=false := by simpa only [actual,tagIsRow] using gate
    refine ⟨out,_,a.seq (Rational.Branch.choose_no (P:=succeed (F:=F) (f:=f) big) noRead done),
      ?_,stable,?_⟩
    · simpa only [chosen,actual,result] using compactProof
    · intro d h
      simp only [chosen,actual,result] at h
      cases h
  | factor d safety =>
    have wired := closeReady mid c (.factor d safety : Outcome N (ZMod N)) rfl rfl (by
      change rat PrivateMixedRationalResultCm.tagAt=Compact.bin 2
      simpa only [actual,ReachedRationalPortCm.tagNumber] using tagTape)
    have factorTape : (sources mid) 1=Pick.Scalar.num N.size d := by
      change rat PrivateMixedRationalResultCm.valueAt=Pick.Scalar.num N.size d
      simpa only [actual,ReachedRationalPortCm.value] using valueTape
    obtain ⟨last,finishCost,closed,ports⟩ := ReachedCRTOutcomeCloseCm.early_exec safety c (sources mid) factorTape
    have ran : ReachedCRTOutcomeCloseCm.block.Exec (closeRead mid) last finishCost := by
      rw [wired]
      exact closed
    obtain ⟨out,done,compactProof,stable⟩ := close_exec (live:=live) mid ran ports
    have noRead : rowTag (peek (bank live mid))=false := by simpa only [actual,tagIsRow] using gate
    refine ⟨out,_,a.seq (Rational.Branch.choose_no (P:=succeed (F:=F) (f:=f) big) noRead done),
      ?_,stable,?_⟩
    · simpa only [chosen,actual,result] using compactProof
    · intro factor selected
      simp only [chosen,actual,result,Option.some.injEq] at selected
      exact selected ▸ safety
  | row z =>
    have retained : live PrivateMixedScalarRecoveryCm.retainedAt=
        (batch (ReachedRow.output windows.field windows.low windows.high) original).reverse := scalarTape
    obtain ⟨privOut,spent,scanned,scalarWord,scalarKept⟩ := PrivateMixedScalarRecoveryCm.reached big live seed
      windows.field windows.low windows.high windows.limit w original reply retained answer status
      scalarRoom scalarContext scalarFits
    have b := scalarExec mid scanned scalarKept (fun _=>rfl)
    let both : Local := {mid with scalar:=privOut}
    obtain ⟨finished,work,fieldRan,packetTape,_⟩ := ResidentRecipeRecoveryMountCm.reached big slots M
      recipeFits.numeric recipeFits.width recipeFits.context source rows A w reply [] signed sealed answer status
    let readyRecipe := ResidentRecipeRecoveryMountCm.bank (Walk.place [] (ResidentRecipeQueueCm.context N f) [])
      (ResidentRecipeRecoveryMountCm.stage source finished)
    have d := recipeExec (F:=F) (f:=f) big both (out:=readyRecipe) fieldRan (fun _=>rfl) (fun _=>rfl)
    let next : Local := {both with recipe:=readyRecipe}
    have wired := closeReady next c (.row z) rfl rfl (by
      change rat PrivateMixedRationalResultCm.tagAt=Compact.bin 1
      simpa only [actual,ReachedRationalPortCm.tagNumber] using tagTape)
    have pack : (sources next) 0=MultiFieldFoldCm.stream ps := by
      change readyRecipe ResidentRecipeRecoveryMountCm.packetsAt=MultiFieldFoldCm.stream ps
      simpa only [ps,List.append_nil] using packetTape
    have publicTape : (sources next) 1=Pick.Scalar.num N.size z.val := by
      change rat PrivateMixedRationalResultCm.valueAt=Pick.Scalar.num N.size z.val
      simpa only [actual,ReachedRationalPortCm.value] using valueTape
    have privateTape : (sources next) 2=Pick.Scalar.num N.size (scalarRoot seed original reply).val :=
      scalarWord
    obtain ⟨last,finishCost,closed,ports,safe⟩ := ReachedCRTOutcomeCloseCm.row_exec A ps
      (scalarRoot seed original reply) z big c (sources next) pack publicTape privateTape
    have ran : ReachedCRTOutcomeCloseCm.block.Exec (closeRead next) last finishCost := by
      rw [wired]
      exact closed
    obtain ⟨out,done,compactProof,stable⟩ := close_exec (live:=live) next ran ports
    have readFields : rowTag (peek (bank live mid))=true := by simpa only [actual,tagIsRow] using gate
    refine ⟨out,_,a.seq (Rational.Branch.choose_yes (D:=close) readFields ((b.seq d).seq done)),?_,stable,?_⟩
    · simpa only [chosen,actual,result] using compactProof
    · simpa only [chosen,actual,result] using safe

end PrivateMixedRecoveryTailCm

#print axioms PrivateMixedRecoveryTailCm.reached
