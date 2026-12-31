/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedRootTagSelectorCm
public import MainMarkedCofinalMountCm
public import CofinalMainResidentReadCm
public import MainActualFloorDispatchCm
public import Batteries.Tactic.OpenPrivate
public import MainCofinalResidentMountCm
import all MainCofinalResidentMountCm
public import CofinalMainSignedContextCm
import all CofinalMainSignedContextCm
import all MainMarkedRootTagSelectorCm
import all MainMarkedCofinalMountCm

public section

/-! Open the corrected Main dispatcher on the saved cofinal query.
The fixed installer derives its ten-tag selector from the same numbers
as the paid level and ordinary floor. -/
noncomputable section
namespace CofinalMainCorrectedKeyCm

open BitTape BitXCode BitYCost
open BitTape.Private.Entry (Setting)
open ProbePlanNumbersCm (Query saved)
open MainCofinalLevelMountCm (query)
open MainLevelTapeNumbersCm (B config)
open MainRetimedMarkedReserveCm (plan)
open MainResidentFloorDispatchCm (stored)
open MainCofinalResidentMountCm (resident)
open MainActualResidentDispatchCm (numerals Bound)
open MainSettledSettingCm (carry)
open CofinalMainSignedContextCm (Tape keyPort planPort contextPort flagPort tempPort)
open TreeIO (tape)
open ExpandedRadixRecoveryCm (injection)
open private savedHeader from MainCofinalResidentMountCm
open private addPart add_part write write_here write_else pairPort pairLink arm
  from CofinalMainSignedContextCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6800000
set_option synthInstance.maxSize 135000

private def keyBody : T :=
  let tag := (T.literal (MainMarkedRootTagSelectorCm.selector .nil).left).mk (savedHeader T.arg.snd)
  .app (.literal MainMarkedCofinalMountCm.program) (T.arg.fst.mk (tag.mk T.arg.snd))

def program : T := .pair keyBody .nil

@[expose] def input (q : Query) (old : T) : T := .pair old (saved q)

@[expose] def selectors (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b) : T×T :=
  let s := query q a b positive lo
  (MainMarkedRootTagSelectorCm.selector (config s),MainMarkedLevelTapeCm.selector (config s))

@[expose] def installed {k : ℕ} (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b)
    (field : Setting k q.N) (probes : T) : Setting k q.N :=
  let s := query q a b positive lo
  let c := plan q.N (B s)
  let drives := selectors q a b positive lo
  resident field (numerals c drives.1 drives.2) (stored c probes)

@[expose] def fare (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b) :=
  MainMarkedCofinalMountCm.fare q a b positive lo+50

theorem counted {k : ℕ} (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b)
    (tail former probes : T) (field : Setting k q.N)
    (bond : field.key=carry field.data former probes)
    (rates : q.tail.right.left=.pair (num a) (.pair (num b) tail)) :
    let s := query q a b positive lo
    let c := plan q.N (B s)
    let drivers := selectors q a b positive lo
    let key := installed q a b positive lo field probes
    Call program (input q field.key) (.pair key.key (.bit true)) (fare q a b positive lo) ∧
      Bound c key drivers.1 drivers.2 (stored c probes) := by
  intro s c drivers key
  obtain ⟨install,bound⟩ := MainMarkedCofinalMountCm.mounted q a b positive lo tail
    drivers.1 former probes field bond rates
  refine ⟨?_,bound⟩
  apply Call.body
  let rho := T.pair (input q field.key) program
  have arg : Within .arg rho (input q field.key) 2 := .arg
  have savedPlan := arg.right
  have data := savedPlan.right.right.right.snd.fst
  change Within _ _ q.tail.right.left _ at data
  rw [rates] at data
  have header : Within (savedHeader T.arg.snd) rho (config s) _ :=
    savedPlan.left.mk (data.left.mk data.right.left)
  have tag : Within ((T.literal (MainMarkedRootTagSelectorCm.selector .nil).left).mk (savedHeader T.arg.snd))
      rho drivers.1 _ := (Within.literal (y:=(MainMarkedRootTagSelectorCm.selector .nil).left)).mk header
  have paid := install.run Within.literal (arg.left.mk (tag.mk savedPlan))
  exact paid.mono (by unfold fare; omega)

private def assemble :=
  (Block.copy planPort contextPort (by nofun)).seq (addPart keyPort (by nofun))

private def clearFlag := Block.clear flagPort
private def clearKey := Block.clear keyPort
private def putKey := Block.move contextPort keyPort (by nofun)

def block := (((((clearFlag.seq assemble).seq arm).seq (pairLink.subcall (TreeIO.body program))).seq
  clearKey).seq putKey).seq clearFlag

def updated (m : Store Tape Cell) (key : T) : Store Tape Cell :=
  write (write m flagPort []) keyPort (tape key)

def work (m : Store Tape Cell) (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b) (old key : T) : ℕ :=
  (m flagPort).length+2+1+
  (3*(tape (saved q)).length+4+1+(5*(tape old).length+9))+1+1+1+
  TreeIO.bill program (input q old) key true (fare q a b positive lo)+1+
  ((tape old).length+2)+1+(4*(tape key).length+7)+1+3

theorem executed {k : ℕ} (m : Store Tape Cell) (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b)
    (tail former probes : T) (field : Setting k q.N)
    (bond : field.key=carry field.data former probes)
    (rates : q.tail.right.left=.pair (num a) (.pair (num b) tail))
    (actual : m keyPort=tape field.key) (savedPlan : m planPort=tape (saved q))
    (blank : m contextPort=[]) (temp : m tempPort=[]) (first : m (.inr (.inr .first))=[]) :
    let s := query q a b positive lo
    let drivers := selectors q a b positive lo
    let key := installed q a b positive lo field probes
    block.Exec m (updated m key.key) (work m q a b positive lo field.key key.key) ∧
      Bound (plan q.N (B s)) key drivers.1 drivers.2 (stored (plan q.N (B s)) probes) := by
  intro s drivers key
  obtain ⟨paid,bound⟩ := counted q a b positive lo tail former probes field bond rates
  let clear := write m flagPort []
  let planLoaded := write clear contextPort (tape (saved q))
  let assembled := write clear contextPort (tape (input q field.key))
  let armed := write assembled flagPort [.bit true]
  let issued := write (write clear contextPort (tape key.key)) flagPort [.bit true]
  let emptyKey := write issued keyPort []
  let moved := write (write emptyKey contextPort []) keyPort (tape key.key)
  have unflagged : clearFlag.Exec m clear ((m flagPort).length+2) :=
    Block.clear_exec _ rfl (write_here _ _ _) (fun _ h=>(write_else _ _ h).symm)
  have fetched : (Block.copy planPort contextPort (by nofun)).Exec clear planLoaded
      (3*(tape (saved q)).length+4) := by
    apply Block.copy_exec _ _ _ (by simpa [clear,write,planPort,flagPort] using savedPlan)
      (by simpa [clear,write,contextPort,flagPort] using blank) (write_here _ _ _)
    exact fun _ h=>(write_else _ _ h).symm
  have add := add_part keyPort (by nofun) planLoaded (by simpa [planLoaded,clear,write,tempPort,contextPort,flagPort] using temp)
  have fieldOnTape : planLoaded keyPort=tape field.key := by
    simpa [planLoaded,clear,write,keyPort,contextPort,flagPort] using actual
  have assembledRun : (addPart keyPort (by nofun)).Exec planLoaded assembled (5*(tape field.key).length+9) := by
    have prefixTape : Cell.bit false::(tape field.key++tape (saved q))=tape (input q field.key) := by
      simp [input,tape,TreeIO.word,bits]
    rw [fieldOnTape,show planLoaded contextPort=tape (saved q) from write_here _ _ _,prefixTape] at add
    convert add using 1
    funext p
    by_cases h : p=contextPort <;> simp [write,planLoaded,assembled,h]
  have setting : arm.Exec assembled armed 1 := by
    apply Order.Control.exec
    intro p
    by_cases h : p=flagPort
    · subst p
      simp [armed,assembled,clear,write,Cmd.act,flagPort,contextPort]
    · simp [armed,write,h,Cmd.act]
  have argBlank : m (.inr (.inr .arg))=[] := temp
  have flagCode : Compact.bin 1=[Cell.bit true] := by decide
  have compiled := pairLink.subrun (TreeIO.one paid) (m:=armed) (s:=issued)
    (by intro p; cases p <;> simp [Link.get,pairLink,injection,pairPort,armed,assembled,clear,write,flagPort,
      contextPort,TreeIO.state,Pair.setup,argBlank,first,flagCode])
    (by intro p; cases p <;> simp [Link.get,pairLink,injection,pairPort,issued,clear,write,flagPort,
      contextPort,TreeIO.state,Pair.setup,argBlank,first,flagCode,key])
    (by
      intro p miss
      have cx : p≠contextPort := by
        intro h; subst p
        have found := pairLink.forward .x contextPort rfl
        cases (miss.symm.trans found)
      have fl : p≠flagPort := by
        intro h; subst p
        have found := pairLink.forward .second flagPort rfl
        cases (miss.symm.trans found)
      simp [armed,issued,assembled,clear,write,cx,fl])
  have oldKey : issued keyPort=tape field.key := by
    simpa [issued,clear,write,keyPort,contextPort,flagPort] using actual
  have discard : clearKey.Exec issued emptyKey ((tape field.key).length+2) :=
    Block.clear_exec _ oldKey (write_here _ _ _) (fun _ h=>(write_else _ _ h).symm)
  have replace : putKey.Exec emptyKey moved (4*(tape key.key).length+7) := by
    apply Block.move_exec contextPort keyPort (by nofun)
    · simp [emptyKey,issued,write,contextPort,keyPort,flagPort]
    · exact write_here _ _ _
    · simp [moved,write,contextPort,keyPort]
    · exact write_here _ _ _
    · intro p hc hk
      simp [moved,write,hc,hk]
  have contextBlank : m (.inl CofinalMainSignedMountCm.contextPort)=[] := blank
  have tidy : clearFlag.Exec moved (updated m key.key) 3 := by
    apply Block.clear_exec (a:=[Cell.bit true]) flagPort
    · simp [moved,emptyKey,issued,write,flagPort,keyPort,contextPort]
    · simp [updated,write,flagPort,keyPort]
    · intro p hf
      by_cases hx : p=contextPort
      · subst p; simp [moved,updated,write,keyPort,contextPort,flagPort,contextBlank]
      · by_cases hk : p=keyPort
        · subst p; simp [moved,updated,write,keyPort,contextPort]
        · simp [moved,emptyKey,issued,clear,updated,write,hf,hx,hk]
  have ran := (((((unflagged.seq (fetched.seq assembledRun)).seq setting).seq compiled).seq discard).seq replace).seq tidy
  exact ⟨by simpa only [block,assemble,work,Nat.add_assoc] using ran,bound⟩

theorem root_dispatch {k M p : ℕ} (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b)
    (field : Setting k q.N) (probes : T)
    (fits : BitYSource.Forms.Fits q.N field.bad field.s M)
    (prime : p.Prime) (small : p≤q.N)
    (early : ∀ i : Fin 10,BitPrivateNumberSchedule.high q.N
      (MainRetimedCutRecurrenceCm.level q.N (ScheduledThresholdCm.coefficient a b) (RetimedMainCallbackCm.routes i))=true) :
    let s := query q a b positive lo
    let c := plan q.N (B s)
    let key := installed q a b positive lo field probes
    Call MainResidentFloorDispatchCm.dispatch (key.rootKey p)
      (BitTape.Private.Source.dispatchTree (c.start key p))
      (MainResidentDispatchCm.rootFee q.N M (MainMarkedRootTagSelectorCm.fare s p)+70) := by
  intro s c key
  let drivers := selectors q a b positive lo
  have bound : Bound c key drivers.1 drivers.2 (stored c probes) := rfl
  have fit : BitYSource.Forms.Fits q.N key.bad key.s M := fits
  exact MainActualFloorDispatchCm.root_dispatch bound fit prime small (MainMarkedRootTagSelectorCm.read s p early)

end CofinalMainCorrectedKeyCm

#print axioms CofinalMainCorrectedKeyCm.counted
#print axioms CofinalMainCorrectedKeyCm.executed
#print axioms CofinalMainCorrectedKeyCm.root_dispatch
