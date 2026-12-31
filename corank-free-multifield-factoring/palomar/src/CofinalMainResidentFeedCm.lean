/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainOptionsCm
public import CofinalMainSignedSchedulerCm
public import BitTapeModMount
import all BitTapeModMount

public section

/-! Compile the reached grouped band packet and the original packed
index into the exact resident Main entry registers, then clear both the
private job staging tape and the Stage-1 setup payload on `Compact.Stack.d`. -/
noncomputable section
namespace CofinalMainResidentFeedCm

open BitTape BitXCode
open ExpandedRadixRecoveryCm (injection)
open TreeIO (tape)
open scoped Classical

set_option maxRecDepth 39000
set_option maxHeartbeats 8200000
set_option synthInstance.maxSize 160000

abbrev Main := CofinalMainSignedSchedulerCm.Tape
abbrev Tape := CofinalMainResidentStageCm.Tape

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bands : Main := CofinalMainSignedSchedulerCm.preludePort
  (.inl (GroupedAuxAfterMainCm.entryPort (.inl (.inl (.inl (.inl .bands))))))

@[expose] def sourceDPort : CofinalMainSignedMountCm.Cofinal :=
  CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .d)

@[expose] def clearSourceD (s : Store CofinalMainSignedMountCm.Cofinal Cell) :
    Store CofinalMainSignedMountCm.Cofinal Cell :=
  fun p => if p = sourceDPort then [] else s p

@[expose] def clearMainD (m : Store Main Cell) : Store Main Cell :=
  fun p => if p = .inl (.inl sourceDPort) then [] else m p

theorem clearSourceD_d (s : Store CofinalMainSignedMountCm.Cofinal Cell) :
    clearSourceD s sourceDPort = [] :=
  ite_eq_left rfl

theorem clearSourceD_other (s : Store CofinalMainSignedMountCm.Cofinal Cell)
    {p : CofinalMainSignedMountCm.Cofinal} (h : p ≠ sourceDPort) :
    clearSourceD s p = s p :=
  ite_eq_right h

theorem clearMainD_start (source : Store CofinalMainSignedMountCm.Cofinal Cell)
    (key : T) (lo hi : ℕ) (ledger : List Cell) :
    clearMainD (CofinalMainSignedContextCm.start source key lo hi ledger) =
      CofinalMainSignedContextCm.start (clearSourceD source) key lo hi ledger := by
  funext p
  rcases p with ((c | q) | (cfg | pr))
  · by_cases h : c = sourceDPort
    · subst h
      change clearMainD (CofinalMainSignedContextCm.start source key lo hi ledger) (.inl (.inl sourceDPort)) =
        clearSourceD source sourceDPort
      simp [clearMainD, clearSourceD]
    · have hne : (.inl (.inl c) : Main) ≠ .inl (.inl sourceDPort) := fun heq =>
        h (Sum.inl.inj (Sum.inl.inj heq))
      change (if (.inl (.inl c) : Main) = .inl (.inl sourceDPort) then [] else source c) =
        (if c = sourceDPort then [] else source c)
      rw [ite_eq_right hne, ite_eq_right h]
  · simp [clearMainD, CofinalMainSignedContextCm.start, CofinalMainSignedContextCm.bank,
      CofinalMainSignedMountCm.bank]
  · cases cfg <;> simp [clearMainD, CofinalMainSignedContextCm.start, CofinalMainSignedContextCm.bank]
  · simp [clearMainD, CofinalMainSignedContextCm.start, CofinalMainSignedContextCm.bank]

private def jobs : Tape := .inr ()

private def scalePort : Pair.Port→Tape
  | .x=>jobs
  | p=>.inl (.inr (.inr p))

private def scale := injection scalePort (by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl)

private def copy := Block.copy (.inl bands : Tape) jobs (by nofun)

private def arm := Order.Control.one (fun (_ : View Tape Cell) i=>
  if i=scalePort .second then .push (.bit true) else .stay)

def loadJobs := (copy.seq arm).seq (scale.subcall (TreeIO.body ExactAuxJobListCm.program))

private def clearJobs := Block.clear jobs
@[expose] def clearD := Block.clear (.inl (.inl (.inl sourceDPort)) : Tape)

def prepare := loadJobs.seq CofinalMainOptionsCm.block
def inside := ((prepare.seq CofinalMainResidentStageCm.block).seq clearJobs).seq clearD
def block : Block Main := BitTape.Mod.Mount.hide inside

@[expose] def readyWith (m : Store Main Cell) (jobData : List Cell) : Store Tape Cell :=
  Sum.elim m (fun _=>jobData)

private def armedWith (m : Store Main Cell) (jobData : List Cell) : Store Tape Cell :=
  fun p=>if p=scalePort .second then [.bit true] else readyWith m jobData p

theorem clearD_exec (out : Store Main Cell) :
    clearD.Exec (Block.fill Unit out) (Block.fill Unit (clearMainD out))
      ((out (.inl (.inl sourceDPort))).length + 2) :=
  Block.clear_exec (m := Block.fill Unit out) (s := Block.fill Unit (clearMainD out))
    (a := out (.inl (.inl sourceDPort))) _ rfl
    (by change clearMainD out (.inl (.inl sourceDPort)) = []; simp [clearMainD])
    (by
      rintro (p | u) off
      · have hp : p ≠ .inl (.inl sourceDPort) := fun h => off (congrArg Sum.inl h)
        change out p = clearMainD out p
        simp [clearMainD, hp]
      · cases u; rfl)

theorem clearD_start_exec (source : Store CofinalMainSignedMountCm.Cofinal Cell)
    (key : T) (lo hi : ℕ) (ledger : List Cell) :
    clearD.Exec (Block.fill Unit (CofinalMainSignedContextCm.start source key lo hi ledger))
      (Block.fill Unit (CofinalMainSignedContextCm.start (clearSourceD source) key lo hi ledger))
      ((source sourceDPort).length + 2) := by
  rw [← clearMainD_start]
  exact clearD_exec (CofinalMainSignedContextCm.start source key lo hi ledger)

theorem job_loaded (m : Store Main Cell) (p : CofinalAuxInputCm.Plan)
    (source : m bands=tape (CofinalAuxInputCm.output p).left)
    (argFree : m (.inr (.inr .arg))=[])
    (resultFree : m (.inr (.inr .first))=[])
    (flagFree : m (.inr (.inr .second))=[]) :
    ∃ work,loadJobs.Exec (Block.fill Unit m)
      (readyWith m (tape (ExactAuxJobListCm.output p.numeric p.bands))) work := by
  let raw := tape (CofinalAuxInputCm.output p).left
  let compiled := tape (ExactAuxJobListCm.output p.numeric p.bands)
  let copied := readyWith m raw
  let marked := armedWith m raw
  have a : copy.Exec (Block.fill Unit m) copied (3*raw.length+4) :=
    Block.copy_exec (m:=Block.fill Unit m) (s:=copied) (a:=raw) _ _ _ source rfl rfl (by
      rintro (_|i) off
      · rfl
      · cases i
        exact (off rfl).elim)
  have b : arm.Exec copied marked 1 := by
    apply Order.Control.exec
    intro i
    by_cases same : i=scalePort .second
    · subst i
      simp [marked,armedWith,copied,readyWith,scalePort,flagFree,Cmd.act]
    · simp [marked,armedWith,same,copied,Cmd.act]
  have flagOne : Compact.bin 1=[Cell.bit true] := by decide
  have flagZero : Compact.bin 0=[] := by
    have size := Compact.bin_len 0
    rw [Nat.size_zero] at size
    exact List.length_eq_zero_iff.mp size
  have c := scale.subrun (ExactAuxJobListCm.reached p) (m:=marked) (s:=readyWith m compiled)
    (by
      intro i
      cases i with
      | x =>
        change raw=marked jobs
        simp only [marked,armedWith,ite_eq_right (by nofun : jobs≠scalePort .second)]
        rfl
      | arg => change []=marked (scalePort .arg); simp [marked,armedWith,scalePort,readyWith,argFree]
      | first => change []=marked (scalePort .first); simp [marked,armedWith,scalePort,readyWith,resultFree]
      | second => change Compact.bin 1=marked (scalePort .second); simp [marked,armedWith,flagOne])
    (by
      intro i
      cases i with
      | x => rfl
      | arg => change []=m (.inr (.inr .arg)); exact argFree.symm
      | first => change []=m (.inr (.inr .first)); exact resultFree.symm
      | second => change Compact.bin 0=m (.inr (.inr .second)); exact flagZero.trans flagFree.symm)
    (by
      rintro (i|u) off
      · have away : (.inl i : Tape)≠scalePort .second := by
          intro same
          cases (off.symm.trans (scale.forward .second _ (congrArg some same.symm)))
        simp [marked,armedWith,readyWith,away]
      · cases u
        cases (off.symm.trans (scale.forward .x jobs rfl)))
  exact ⟨_,(a.seq b).seq c⟩

theorem installed (m out : Store Main Cell) (p : CofinalAuxInputCm.Plan) (N k limit : ℕ)
    (source : m bands=tape (CofinalAuxInputCm.output p).left)
    (argFree : m (.inr (.inr .arg))=[])
    (resultFree : m (.inr (.inr .first))=[])
    (flagFree : m (.inr (.inr .second))=[])
    (original : readyWith m [] (CofinalMainOptionsCm.word .x)=Compact.bin N)
    (scheduled : readyWith m [] (CofinalMainOptionsCm.word .j)=Compact.bin (BitYBatch.pack k limit))
    {work : ℕ}
    (resident : let encoded := tape (ExactAuxJobListCm.output p.numeric p.bands)
      CofinalMainResidentStageCm.block.Exec (CofinalMainOptionsCm.output (readyWith m encoded) k)
        (readyWith out encoded) work) :
    ∃ paid,block.Exec m (clearMainD out) paid := by
  let encoded := tape (ExactAuxJobListCm.output p.numeric p.bands)
  let loaded := readyWith m encoded
  obtain ⟨_,a⟩ := job_loaded m p source argFree resultFree flagFree
  have options := (CofinalMainOptionsCm.installed loaded N k limit
    original scheduled argFree resultFree flagFree).1
  have emptied : clearJobs.Exec (readyWith out encoded) (Block.fill Unit out) (encoded.length+2) :=
    Block.clear_exec (m:=readyWith out encoded) (s:=Block.fill Unit out) (a:=encoded) _ rfl rfl (by
      rintro (_|i) off
      · rfl
      · cases i
        exact (off rfl).elim)
  have clearedD := clearD_exec out
  exact ⟨_,BitTape.Mod.Mount.hide_exec (P:=inside) ((((a.seq options).seq resident).seq emptied).seq clearedD)⟩

end CofinalMainResidentFeedCm

#print axioms CofinalMainResidentFeedCm.clearSourceD_d
#print axioms CofinalMainResidentFeedCm.clearSourceD_other
#print axioms CofinalMainResidentFeedCm.clearMainD_start
#print axioms CofinalMainResidentFeedCm.clearD_exec
#print axioms CofinalMainResidentFeedCm.clearD_start_exec
#print axioms CofinalMainResidentFeedCm.job_loaded
#print axioms CofinalMainResidentFeedCm.installed
