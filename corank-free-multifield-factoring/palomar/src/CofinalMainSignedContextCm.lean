/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainSignedMountCm
public import BitTapePackWire
public import BitTapeTreeStep
import all BitTapePackWire
import all BitTapeTreeStep

public section

/-! Install the native Main queue context from the cofinal plan,
the resident field key, and the reached rational bounds. -/
noncomputable section
namespace CofinalMainSignedContextCm

open BitTape BitXCode BitYCost
open BitTape.Packing
open ExpandedRadixRecoveryCm (injection sub overlay overlay_at overlay_off drawSub)
open CofinalMainSignedMountCm (savedPlanPort)
open CappedPrivateDescendantWalkCm (context)
open ProbePlanNumbersCm (Query saved)
open TreeIO (tape)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 5800000
set_option synthInstance.maxSize 135000

abbrev Native := CofinalMainSignedMountCm.Tape

inductive Config where
  | key | bounds
  deriving DecidableEq

@[expose] instance : Fintype Config := ⟨{.key,.bounds},by intro i; cases i <;> simp⟩

abbrev Tape := Native ⊕ (Config ⊕ Pair.Port)

@[expose] def keyPort : Tape := .inr (.inl .key)
@[expose] def boundsPort : Tape := .inr (.inl .bounds)
@[expose] def planPort : Tape := .inl (.inl savedPlanPort)
@[expose] def contextPort : Tape := .inl CofinalMainSignedMountCm.contextPort
@[expose] def signedPort : Tape := .inl CofinalMainSignedMountCm.signedPort
@[expose] def tempPort : Tape := .inr (.inr .arg)
@[expose] def flagPort : Tape := .inr (.inr .second)

@[expose] def bank (native : Store Native Cell) (key bounds : List Cell) : Store Tape Cell
  | .inl i => native i
  | .inr (.inl .key) => key
  | .inr (.inl .bounds) => bounds
  | .inr (.inr _) => []

private def write (m : Store Tape Cell) (there : Tape) (xs : List Cell) : Store Tape Cell :=
  fun p=>if p=there then xs else m p

private theorem write_here (m : Store Tape Cell) (there : Tape) (xs : List Cell) :
    write m there xs there=xs := by simp [write]

private theorem write_else (m : Store Tape Cell) {p there : Tape} (xs : List Cell) (apart : p≠there) :
    write m there xs p=m p := by simp [write,apart]

private def catPort : Once.Port→Tape
  | .x => tempPort
  | .out => contextPort

private def cat := injection catPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

private def prefixRule (_ : View Tape Cell) (p : Tape) : Cmd Cell :=
  if p=contextPort then .push (.bit false) else .stay

private def prepend := Order.Control.one prefixRule

private def addPart (src : Tape) (apart : src≠tempPort) :=
  ((Block.copy src tempPort apart).seq (cat.subcall Wire.Cat.block)).seq prepend

private theorem add_part (src : Tape) (apart : src≠tempPort) (m : Store Tape Cell)
    (empty : m tempPort=[]) :
    (addPart src apart).Exec m (write m contextPort (.bit false::(m src++m contextPort)))
      (5*(m src).length+9) := by
  let copied := write m tempPort (m src)
  let merged := write m contextPort (m src++m contextPort)
  have copiedRun : (Block.copy src tempPort apart).Exec m copied (3*(m src).length+4) :=
    Block.copy_exec _ _ _ rfl empty (write_here _ _ _) (fun _ h=>(write_else _ _ h).symm)
  have ctxApart : contextPort≠tempPort := by nofun
  have catRun := cat.subrun (Wire.Cat.exec (m src) (m contextPort)) (m:=copied) (s:=merged)
    (by
      intro p
      cases p
      · change m src=copied tempPort
        exact (write_here _ _ _).symm
      · change m contextPort=copied contextPort
        exact (write_else _ _ ctxApart).symm)
    (by
      intro p
      cases p
      · change ([] : List Cell)=merged tempPort
        exact ((write_else _ _ ctxApart.symm).trans empty).symm
      · change m src++m contextPort=merged contextPort
        exact (write_here _ _ _).symm)
    (by
      intro p off
      have t : p≠tempPort := by
        intro h
        subst p
        cases (off.symm.trans (cat.forward .x tempPort rfl))
      have c : p≠contextPort := by
        intro h
        subst p
        cases (off.symm.trans (cat.forward .out contextPort rfl))
      simp [copied,merged,write,t,c])
  have pushRun : prepend.Exec merged (write m contextPort (.bit false::(m src++m contextPort))) 1 := by
    apply Order.Control.exec
    intro p
    by_cases h : p=contextPort
    · subst p
      simp [prefixRule,write,merged,Cmd.act]
    · simp [prefixRule,write,merged,h,Cmd.act]
  exact (copiedRun.seq catRun).seq pushRun |>.mono (by omega)

private def pairPort : Pair.Port→Tape
  | .x => contextPort
  | i => .inr (.inr i)

private def pairLink := injection pairPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

@[expose] def input (key bounds plan : T) : T := .pair key (.pair bounds plan)

private def formatBody :=
  let req := T.arg
  let identity := (T.literal (num 0)).mk req.fst
  let data := req.snd.snd.fst.mk (identity.mk req.snd.fst)
  data.mk (.literal (.bit false))

def program : T := .pair formatBody .nil

theorem counted (q : Query) (key : T) (lo hi : ℕ) :
    Call program (input key (BandLowerDependenciesCm.bounds lo hi) (saved q))
      (.pair (context q.N lo hi key 0) (.bit false)) 45 := by
  apply Call.body
  have req : Within .arg (.pair (input key (BandLowerDependenciesCm.bounds lo hi) (saved q)) program)
      (input key (BandLowerDependenciesCm.bounds lo hi) (saved q)) 2 := .arg
  have number : Within _ _ (num q.N) _ := req.right.right.left
  have identity := (Within.literal (y:=num 0)).mk req.left
  exact ((number.mk (identity.mk req.right.left)).mk (Within.literal (y:=T.bit false))).mono (by decide)

private def arm := Order.Control.one (fun (_ : View Tape Cell) p=>
  if p=flagPort then .push (.bit true) else .stay)

def prepare : Block Tape :=
  ((((Block.copy planPort contextPort (by nofun)).seq (addPart boundsPort (by nofun))).seq
    (addPart keyPort (by nofun))).seq arm).seq (pairLink.subcall (TreeIO.body program))

def ready (m : Store Tape Cell) (N lo hi : ℕ) (key : T) : Store Tape Cell :=
  write m contextPort (tape (context N lo hi key 0))

def fare (q : Query) (key : T) (lo hi : ℕ) : ℕ :=
  let plan := tape (saved q)
  let bounds := tape (BandLowerDependenciesCm.bounds lo hi)
  let controls := tape key
  let value := input key (BandLowerDependenciesCm.bounds lo hi) (saved q)
  3*plan.length+4+1+(5*bounds.length+9)+1+(5*controls.length+9)+1+1+1+
    TreeIO.bill program value (context q.N lo hi key 0) false 45

theorem prepared (m : Store Tape Cell) (q : Query) (key : T) (lo hi : ℕ)
    (plan : m planPort=tape (saved q)) (resident : m keyPort=tape key)
    (bounds : m boundsPort=tape (BandLowerDependenciesCm.bounds lo hi))
    (blank : m contextPort=[]) (aux : m tempPort=[]) (first : m (.inr (.inr .first))=[])
    (unarmed : m flagPort=[]) :
    prepare.Exec m (ready m q.N lo hi key) (fare q key lo hi) := by
  let pair := BandLowerDependenciesCm.bounds lo hi
  let value := input key pair (saved q)
  let start := write m contextPort (tape (saved q))
  let middle := write m contextPort (tape (.pair pair (saved q)))
  let packed := write m contextPort (tape value)
  let armed := write packed flagPort [.bit true]
  have ctxTemp : tempPort≠contextPort := by nofun
  have boundCtx : boundsPort≠contextPort := by nofun
  have keyCtx : keyPort≠contextPort := by nofun
  have boot : (Block.copy planPort contextPort (by nofun)).Exec m start (3*(tape (saved q)).length+4) :=
    Block.copy_exec _ _ _ plan blank (write_here _ _ _) (fun _ h=>(write_else _ _ h).symm)
  have half := add_part boundsPort (by nofun) start (by simpa [start,write,ctxTemp] using aux)
  have pack := add_part keyPort (by nofun) middle (by simpa [middle,write,ctxTemp] using aux)
  have armedRun : arm.Exec packed armed 1 := by
    apply Order.Control.exec
    intro p
    by_cases h : p=flagPort
    · subst p
      have emptyFlag : m (.inr (.inr .second))=[] := unarmed
      simp [armed,packed,write,Cmd.act,flagPort,contextPort,emptyFlag]
    · simp [armed,write,h,Cmd.act]
  have half' : (addPart boundsPort (by nofun)).Exec start middle (5*(tape pair).length+9) := by
    have words : .bit false::(tape pair++tape (saved q))=tape (.pair pair (saved q)) := by
      simp [tape,TreeIO.word,bits]
    rw [show start boundsPort=tape pair from (write_else _ _ boundCtx).trans bounds,
      show start contextPort=tape (saved q) from write_here _ _ _,words] at half
    convert half using 1
    funext p
    by_cases h : p=contextPort <;> simp [write,start,middle,h]
  have pack' : (addPart keyPort (by nofun)).Exec middle packed (5*(tape key).length+9) := by
    have words : .bit false::(tape key++tape (.pair pair (saved q)))=tape value := by
      simp [value,input,tape,TreeIO.word,bits]
    rw [show middle keyPort=tape key from (write_else _ _ keyCtx).trans resident,
      show middle contextPort=tape (.pair pair (saved q)) from write_here _ _ _,words] at pack
    convert pack using 1
    funext p
    by_cases h : p=contextPort <;> simp [write,middle,packed,h]
  have run := pairLink.subrun (TreeIO.one (counted q key lo hi)) (m:=armed) (s:=ready m q.N lo hi key)
    (by
      have emptyArg : m (.inr (.inr .arg))=[] := aux
      intro p
      cases p <;> simp [Link.get,pairLink,injection,pairPort,armed,packed,write,flagPort,
        contextPort,TreeIO.state,Pair.setup,emptyArg,first,value,pair]
      rfl)
    (by
      have emptyArg : m (.inr (.inr .arg))=[] := aux
      have emptyFlag : m (.inr (.inr .second))=[] := unarmed
      intro p
      cases p <;> simp [Link.get,pairLink,injection,pairPort,ready,write,
        contextPort,TreeIO.state,Pair.setup,emptyArg,first,emptyFlag]
      decide)
    (by
      intro p missing
      have ctx : p≠contextPort := by
        intro h
        subst p
        cases (missing.symm.trans (pairLink.forward .x contextPort rfl))
      have flag : p≠flagPort := by
        intro h
        subst p
        cases (missing.symm.trans (pairLink.forward .second flagPort rfl))
      simp [armed,packed,ready,write,ctx,flag])
  exact (((boot.seq half').seq pack').seq armedRun).seq run

private def nativeLink := injection (J:=Tape) Sum.inl (fun _ _ eq=>Sum.inl.inj eq)

def block : Draw.Block Tape := prepare.draw.seq (nativeLink.drawSub CofinalMainSignedMountCm.block)

@[expose] def blankQueue (ledger : List Cell) : Store CofinalMainSignedMountCm.Queue Cell
  | .inl .rev => ledger
  | _ => []

@[expose] def start (source : Store CofinalMainSignedMountCm.Cofinal Cell)
    (key : T) (lo hi : ℕ) (ledger : List Cell) : Store Tape Cell :=
  bank (CofinalMainSignedMountCm.bank source (blankQueue ledger))
    (tape key) (tape (BandLowerDependenciesCm.bounds lo hi))

theorem start_prepared (source : Store CofinalMainSignedMountCm.Cofinal Cell)
    (q : Query) (key : T) (lo hi : ℕ) (ledger : List Cell)
    (plan : source savedPlanPort=tape (saved q)) :
    prepare.Exec (start source key lo hi ledger)
      (bank (CofinalMainSignedMountCm.readyStore source q.N lo hi 0 key ledger)
        (tape key) (tape (BandLowerDependenciesCm.bounds lo hi))) (fare q key lo hi) := by
  have loaded := prepared (start source key lo hi ledger) q key lo hi plan rfl rfl rfl rfl rfl rfl
  convert loaded using 1
  funext p
  rcases p with ((p | (p | p)) | (p | p))
  · rfl
  · cases p <;> rfl
  · cases p; rfl
  · cases p <;> rfl
  · cases p <;> rfl

theorem native_after_plan (source : Store CofinalMainSignedMountCm.Cofinal Cell)
    (q : Query) (key : T) (lo hi : ℕ) (ledger newest : List Cell)
    (plan : source savedPlanPort=tape (saved q)) {ordinal work : ℕ} {coins : List Bool}
    (run : CofinalMainSignedMountCm.block.Exec
      (CofinalMainSignedMountCm.readyStore source q.N lo hi 0 key ledger)
      (CofinalMainSignedMountCm.finishStore source q.N lo hi ordinal key newest) coins work) :
    block.Exec (start source key lo hi ledger)
      (bank (CofinalMainSignedMountCm.finishStore source q.N lo hi ordinal key newest)
        (tape key) (tape (BandLowerDependenciesCm.bounds lo hi)))
      coins (fare q key lo hi+1+work) := by
  let initial := bank (CofinalMainSignedMountCm.readyStore source q.N lo hi 0 key ledger)
    (tape key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let output := bank (CofinalMainSignedMountCm.finishStore source q.N lo hi ordinal key newest)
    (tape key) (tape (BandLowerDependenciesCm.bounds lo hi))
  have mounted := nativeLink.drawRun run (m:=initial) (s:=output)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (p|p) h
      · have eq := nativeLink.forward p (.inl p) rfl
        rw [eq] at h
        cases h
      · rcases p with p|p
        · cases p <;> rfl
        · rfl)
  exact (start_prepared source q key lo hi ledger plan).draw.seq mounted

end CofinalMainSignedContextCm

#print axioms CofinalMainSignedContextCm.counted
#print axioms CofinalMainSignedContextCm.prepared
#print axioms CofinalMainSignedContextCm.native_after_plan
