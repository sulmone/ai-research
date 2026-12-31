/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWinningRecoveryBootCm
public import Batteries.Tactic.OpenPrivate
import all CofinalWinningRecoveryBootCm

public section

/-! The mixed recovery boot writes exact native reader states at the
original modulus width. -/
noncomputable section
namespace CofinalRecoveryBootExecCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open CofinalWinningRecoveryBootCm
open CofinalPrepareReceiptsCm (Tape)
open CofinalWinningRecoveryBootCm (publicAt constant)
open private scratch projection project copy width copyPad padPort padLink pad seedOne setCell pushAll from CofinalWinningRecoveryBootCm
open CofinalWinningRecoveryBootCm (numeric)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9800000
set_option synthInstance.maxSize 179000

local instance : DecidableEq Full := Classical.decEq _

@[expose] def write (s : Store Full Cell) (p : Full) (v : List Cell) : Store Full Cell := fun i=>if i=p then v else s i

theorem here (s : Store Full Cell) (p : Full) (v : List Cell) : write s p v p=v := ite_eq_left rfl

theorem away (s : Store Full Cell) (p q : Full) (v : List Cell) (dis : q≠p) : write s p v q=s q := ite_eq_right dis

private theorem copy_exec (s : Store Full Cell) (i j : Tape) (same : i≠j) (empty : s (publicAt j)=[]) :
    (copy i j same).Exec s (write s (publicAt j) (s (publicAt i))) (3*(s (publicAt i)).length+4) :=
  Block.copy_exec _ _ _ rfl empty (here _ _ _) (fun _ h=>(away _ _ _ _ h).symm)

private theorem width_exec (s : Store Full Cell) (packet : T) (N k : ℕ) (f : T)
    (exact : packet=CofinalCRTResidentContextsCm.output N N.size k f)
    (saved : s (.inl (.inr ()))=tape packet) (blank : s (publicAt queryWidth)=[])
    (scratchFree : ∀ p,s (scratch p)=[]) :
    width.Exec s (write s (publicAt queryWidth) (tape (num N.size))) (ResidentTreeProjectionCm.fee [false,true,false] packet) := by
  have ran := ResidentTreeProjectionCm.run [false,true,false] packet
  have selected : RunBandPlanCm.follow [false,true,false] packet=num N.size := by rw [exact,width_packet]
  rw [selected] at ran
  apply project.subrun ran
  · rintro (p|p)
    · cases p <;> exact (scratchFree _).symm
    · cases p
      · exact saved.symm
      · exact blank.symm
  · rintro (p|p)
    · cases p <;> exact ((away s (publicAt queryWidth) (scratch _) (tape (num N.size)) (by nofun)).trans (scratchFree _)).symm
    · cases p
      · exact ((away s (publicAt queryWidth) _ (tape (num N.size)) (by nofun)).trans saved).symm
      · exact (here _ _ _).symm
  · intro i off
    have apart : i≠publicAt queryWidth := by
      intro h
      subst i
      cases (off.symm.trans (project.forward (.inr true) (publicAt queryWidth) rfl))
    exact (away _ _ _ _ apart).symm

private theorem copy_modulus (s : Store Full Cell) (N : ℕ) (actual : s (publicAt original)=Compact.bin N)
    (free : s (scratch .arg)=[]) :
    copyPad.Exec s (write s (scratch .arg) (Compact.bin N)) (3*N.size+4) := by
  have c := Block.copy_exec (publicAt original) (scratch .arg) (by nofun) actual free
    (here s (scratch .arg) (Compact.bin N)) (fun i h=>(away _ _ _ _ h).symm)
  simpa only [copyPad,Compact.bin_len] using c

private def padded (s : Store Full Cell) (p : Tape) (N d : ℕ) :=
  write (write s (scratch .arg) []) (publicAt p) (Pick.Scalar.num N.size d)

private theorem pad_exec (s : Store Full Cell) (N : ℕ) (one : Bool) (bound : one.toNat<N)
    (modulus : s (scratch .arg)=Compact.bin N)
    (digit : s (padPort one true)=Compact.bin one.toNat) :
    (pad one).Exec s (padded s (if one then scalarAcc else queryZeros) N one.toNat) (5*N.size+10) := by
  have pre := PrePad.exec bound
  rw [←BitTape.Mod.Update.low_eq] at pre
  apply (padLink one).subrun pre
  · intro b
    cases b
    · exact modulus.symm
    · exact digit.symm
  · intro b
    cases b
    · exact ((away _ _ _ _ (by nofun)).trans (here _ _ _)).symm
    · exact (here _ _ _).symm
  · intro p off
    have noScratch : p≠scratch .arg := by
      intro h
      subst p
      cases (off.symm.trans ((padLink one).forward false (scratch .arg) rfl))
    have noResult : p≠padPort one true := by
      intro h
      subst p
      cases (off.symm.trans ((padLink one).forward true (padPort one true) rfl))
    exact ((away _ _ _ _ noResult).trans (away _ _ _ _ noScratch)).symm

private theorem put_one (s : Store Full Cell) (free : s (publicAt scalarAcc)=[]) :
    seedOne.Exec s (write s (publicAt scalarAcc) (Compact.bin 1)) 1 := by
  apply Order.Control.exec
  intro p
  by_cases atAcc : p=publicAt scalarAcc
  · subst p
    simp [write,Cmd.act,free,Compact.bin,BitXHeap.encode,bits]
  · simp [write,Cmd.act,atAcc]

/-- The premises refer only to named raw tapes, with no theorem-level
budget, count, or replacement control supplied to the block. -/
structure Blank (m : Store Tape Cell) : Prop where
  queryWidth : m CofinalWinningRecoveryBootCm.queryWidth=[]
  tableWidth : m CofinalWinningRecoveryBootCm.tableWidth=[]
  scalarWidth : m CofinalWinningRecoveryBootCm.scalarWidth=[]
  queryZeros : m CofinalWinningRecoveryBootCm.queryZeros=[]
  regroupZeros : m CofinalWinningRecoveryBootCm.regroupZeros=[]
  scalarAcc : m CofinalWinningRecoveryBootCm.scalarAcc=[]
  scalarMod : m CofinalWinningRecoveryBootCm.scalarMod=[]
  productMod : m CofinalWinningRecoveryBootCm.productMod=[]
  rationalMod : m CofinalWinningRecoveryBootCm.rationalMod=[]
  rowsContext : m CofinalWinningRecoveryBootCm.rowsContext=[]
  peelContext : m CofinalWinningRecoveryBootCm.peelContext=[]
  peelFlag : m CofinalWinningRecoveryBootCm.peelFlag=[]
  parityFlag : m CofinalWinningRecoveryBootCm.parityFlag=[]
  rationalView : m CofinalWinningRecoveryBootCm.rationalView=[]
  rationalViewFlag : m CofinalWinningRecoveryBootCm.rationalViewFlag=[]
  rationalEval : m CofinalWinningRecoveryBootCm.rationalEval=[]
  rationalEvalFlag : m CofinalWinningRecoveryBootCm.rationalEvalFlag=[]
  queryContext : m CofinalWinningRecoveryBootCm.queryContext=[]
  sparseHeader : m CofinalWinningRecoveryBootCm.sparseHeader=[]

@[expose] def bank (m : Store Tape Cell) (packet : T) : Store Port Cell := Sum.elim m (fun _=>tape packet)

@[expose] def expose (s : Store Full Cell) : Store Port Cell := fun i=>s (.inl i)

@[expose] def widthState (s : Store Full Cell) (N : ℕ) :=
  write (write (write s (publicAt queryWidth) (tape (num N.size))) (publicAt tableWidth) (tape (num N.size)))
    (publicAt scalarWidth) (tape (num N.size))

@[expose] def numericState (s : Store Full Cell) (N : ℕ) :=
  let a := widthState s N
  let b := write a (publicAt queryZeros) (Pick.Scalar.num N.size 0)
  let c := write b (publicAt regroupZeros) (Pick.Scalar.num N.size 0)
  let d := write c (publicAt scalarAcc) (Pick.Scalar.num N.size 1)
  let e := write d (publicAt scalarMod) (Compact.bin N)
  let f := write e (publicAt productMod) (Compact.bin N)
  write f (publicAt rationalMod) (Compact.bin N)

theorem width_aside (s : Store Full Cell) (N : ℕ) (p : Full)
    (h₁ : p≠publicAt queryWidth) (h₂ : p≠publicAt tableWidth) (h₃ : p≠publicAt scalarWidth) :
    widthState s N p=s p := by simp only [widthState,write,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃]

theorem numeric_aside (s : Store Full Cell) (N : ℕ) (p : Full)
    (h₁ : p≠publicAt queryWidth) (h₂ : p≠publicAt tableWidth) (h₃ : p≠publicAt scalarWidth)
    (h₄ : p≠publicAt queryZeros) (h₅ : p≠publicAt regroupZeros) (h₆ : p≠publicAt scalarAcc)
    (h₇ : p≠publicAt scalarMod) (h₈ : p≠publicAt productMod) (h₉ : p≠publicAt rationalMod) :
    numericState s N p=s p := by
  simp only [numericState,write,ite_eq_right h₄,ite_eq_right h₅,ite_eq_right h₆,ite_eq_right h₇,
    ite_eq_right h₈,ite_eq_right h₉,width_aside s N p h₁ h₂ h₃]

private theorem erase_scratch (s : Store Full Cell) (N d : ℕ) (p : Tape) (blank : s (scratch .arg)=[]) :
    padded (write s (scratch .arg) (Compact.bin N)) p N d=write s (publicAt p) (Pick.Scalar.num N.size d) := by
  funext i
  by_cases same : i=scratch .arg
  · subst i
    simp [padded,write,blank,show scratch .arg≠publicAt p by nofun]
  · simp [padded,write,same]

private theorem overwrite_seed (s : Store Full Cell) (N : ℕ) :
    write (write s (publicAt scalarAcc) (Compact.bin 1)) (publicAt scalarAcc) (Pick.Scalar.num N.size 1)=
      write s (publicAt scalarAcc) (Pick.Scalar.num N.size 1) := by
  funext i
  by_cases h : i=publicAt scalarAcc <;> simp [write,h]

theorem numeric_reached (m : Store Tape Cell) (N k : ℕ) (f : T) (big : 1<N)
    (modulus : m original=Compact.bin N) (blank : Blank m) :
    let s := Block.fill Pair.Port (bank m (CofinalCRTResidentContextsCm.output N N.size k f))
    ∃ work,numeric.Exec s (numericState s N) work := by
  intro s
  let packet := CofinalCRTResidentContextsCm.output N N.size k f
  let wb := tape (num N.size)
  let a := write s (publicAt queryWidth) wb
  let b := write a (publicAt tableWidth) wb
  let c := widthState s N
  let z := write c (publicAt queryZeros) (Pick.Scalar.num N.size 0)
  let r := write z (publicAt regroupZeros) (Pick.Scalar.num N.size 0)
  let u := write r (publicAt scalarAcc) (Pick.Scalar.num N.size 1)
  let modValue := Compact.bin N
  let d := write u (publicAt scalarMod) modValue
  let e := write d (publicAt productMod) modValue
  have aa := width_exec s packet N k f rfl rfl blank.queryWidth (fun _=>rfl)
  have ab := copy_exec a queryWidth tableWidth (by nofun)
    ((away s _ _ _ (by nofun)).trans blank.tableWidth)
  have ab' : (copy queryWidth tableWidth (by nofun)).Exec a (write a (publicAt tableWidth) wb)
      (3*wb.length+4) := by
    have h : a (publicAt queryWidth)=wb := here s _ _
    rw [h] at ab
    exact ab
  have ac := copy_exec b queryWidth scalarWidth (by nofun)
    ((away a _ _ _ (by nofun)).trans ((away s _ _ _ (by nofun)).trans blank.scalarWidth))
  have readWidth : b (publicAt queryWidth)=wb := (away a _ _ _ (by nofun)).trans (here s _ _)
  have ac' : (copy queryWidth scalarWidth (by nofun)).Exec b (write b (publicAt scalarWidth) wb)
      (3*wb.length+4) := by
    rw [readWidth] at ac
    exact ac
  have widthKeep (p : Full) (hq : p≠publicAt queryWidth) (ht : p≠publicAt tableWidth) (hs : p≠publicAt scalarWidth) :
      c p=s p := width_aside s N p hq ht hs
  have nRead : c (publicAt original)=modValue := (widthKeep _ (by nofun) (by nofun) (by nofun)).trans modulus
  have scratchFree : c (scratch .arg)=[] := widthKeep _ (by nofun) (by nofun) (by nofun)
  have dz := copy_modulus c N nRead scratchFree
  have dzpad := pad_exec (write c (scratch .arg) modValue) N false (Nat.zero_lt_of_lt big)
    (here c _ _) ((away c _ _ _ (by nofun)).trans ((widthKeep _ (by nofun) (by nofun) (by nofun)).trans blank.queryZeros))
  simp only [modValue, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false] at dzpad
  rw [erase_scratch c N 0 queryZeros scratchFree] at dzpad
  have dr := copy_exec z queryZeros regroupZeros (by nofun)
    ((away c _ _ _ (by nofun)).trans ((widthKeep _ (by nofun) (by nofun) (by nofun)).trans blank.regroupZeros))
  have dr' : (copy queryZeros regroupZeros (by nofun)).Exec z
      (write z (publicAt regroupZeros) (Pick.Scalar.num N.size 0)) (3*(Pick.Scalar.num N.size 0).length+4) := by
    have hz : z (publicAt queryZeros) = Pick.Scalar.num N.size 0 := here c (publicAt queryZeros) (Pick.Scalar.num N.size 0)
    rw [hz] at dr
    exact dr
  have rKeep (p : Full) (h₀ : p≠publicAt regroupZeros) (h₁ : p≠publicAt queryZeros) : r p=c p :=
    (away z _ _ _ h₀).trans (away c _ _ _ h₁)
  have rScratch : r (scratch .arg)=[] := (rKeep _ (by nofun) (by nofun)).trans scratchFree
  have rRead : r (publicAt original)=modValue := (rKeep _ (by nofun) (by nofun)).trans nRead
  have du := copy_modulus r N rRead rScratch
  let seeded := write (write r (scratch .arg) modValue) (publicAt scalarAcc) (Compact.bin 1)
  have seedFree : write r (scratch .arg) modValue (publicAt scalarAcc)=[] :=
    (away r _ _ _ (by nofun)).trans ((rKeep _ (by nofun) (by nofun)).trans
      ((widthKeep _ (by nofun) (by nofun) (by nofun)).trans blank.scalarAcc))
  have one := put_one (write r (scratch .arg) modValue) seedFree
  have invert : seeded=write (write r (publicAt scalarAcc) (Compact.bin 1)) (scratch .arg) modValue := by
    funext p
    by_cases h : p=publicAt scalarAcc
    · subst p; simp [seeded,write,show publicAt scalarAcc≠scratch .arg by nofun]
    · simp [seeded,write,h]
  have dpad := pad_exec seeded N true big
    ((away _ _ _ _ (by nofun)).trans (here r _ _)) (here _ _ _)
  simp only [↓reduceIte, Bool.toNat_true] at dpad
  have scratch0 : write r (publicAt scalarAcc) (Compact.bin 1) (scratch .arg)=[] :=
    (away _ _ _ _ (by nofun)).trans rScratch
  have outOne : padded seeded scalarAcc N 1=u :=
    (congrArg (fun p=>padded p scalarAcc N 1) invert).trans
      ((erase_scratch (write r (publicAt scalarAcc) (Compact.bin 1)) N 1 scalarAcc scratch0).trans (overwrite_seed r N))
  rw [outOne] at dpad
  have prior (p : Full) (ha : p≠publicAt scalarAcc) (hz : p≠publicAt queryZeros)
      (hr : p≠publicAt regroupZeros) : u p=c p := (away r _ _ _ ha).trans (rKeep p hr hz)
  have readU : u (publicAt original)=modValue := (prior _ (by nofun) (by nofun) (by nofun)).trans nRead
  have mod1 := copy_exec u original scalarMod (by nofun) ((prior _ (by nofun) (by nofun) (by nofun)).trans
    ((widthKeep _ (by nofun) (by nofun) (by nofun)).trans blank.scalarMod))
  have mod1' : (copy original scalarMod (by nofun)).Exec u (write u (publicAt scalarMod) modValue)
      (3*modValue.length+4) := by
    rw [readU] at mod1
    exact mod1
  have mod2 := copy_exec d original productMod (by nofun) ((away u _ _ _ (by nofun)).trans
    ((prior _ (by nofun) (by nofun) (by nofun)).trans
      ((widthKeep _ (by nofun) (by nofun) (by nofun)).trans blank.productMod)))
  have readD : d (publicAt original)=modValue := (away u _ _ _ (by nofun)).trans readU
  have mod2' : (copy original productMod (by nofun)).Exec d (write d (publicAt productMod) modValue)
      (3*modValue.length+4) := by
    rw [readD] at mod2
    exact mod2
  have mod3 := copy_exec e original rationalMod (by nofun) ((away d _ _ _ (by nofun)).trans
    ((away u _ _ _ (by nofun)).trans ((prior _ (by nofun) (by nofun) (by nofun)).trans
      ((widthKeep _ (by nofun) (by nofun) (by nofun)).trans blank.rationalMod))))
  have readE : e (publicAt original)=modValue := (away d _ _ _ (by nofun)).trans readD
  have mod3' : (copy original rationalMod (by nofun)).Exec e (write e (publicAt rationalMod) modValue)
      (3*modValue.length+4) := by
    rw [readE] at mod3
    exact mod3
  exact ⟨_,((((((((((aa.seq ab').seq ac').seq dz).seq dzpad).seq dr').seq du).seq one).seq dpad).seq mod1').seq mod2').seq mod3'⟩

private theorem set_blank (s : Store Full Cell) (p : Tape) (c : Cell) (h : s (publicAt p)=[]) :
    (setCell p c).Exec s (write s (publicAt p) [c]) 1 := by
  apply Order.Control.exec
  intro i
  by_cases same : i=publicAt p
  · subst i
    simp [write,h,Cmd.act]
  · simp [write,same,Cmd.act]

private theorem set_tail (s : Store Full Cell) (p : Tape) (c : Cell) (t : List Cell) :
    (setCell p c).Exec (write s (publicAt p) t) (write s (publicAt p) (c::t)) 1 := by
  apply Order.Control.exec
  intro i
  by_cases same : i=publicAt p <;> simp [write,same,Cmd.act]

private theorem pieces (s : Store Full Cell) (p : Tape) (xs last : List Cell) :
    (pushAll p xs).Exec (write s (publicAt p) last) (write s (publicAt p) (xs++last)) (2*xs.length+1) := by
  induction xs with
  | nil => exact Order.Control.exec _ _ _ (fun _=>rfl)
  | cons c cs ih => exact (ih.seq (set_tail s p c (cs++last))).mono (by simp only [List.length_cons]; omega)

@[expose] def marked (s : Store Full Cell) (p : Tape) := write s (publicAt p) [Cell.bit true]

theorem marked_aside (s : Store Full Cell) (p : Tape) (i : Full) (apart : i≠publicAt p) : marked s p i=s i :=
  away s _ _ _ apart

@[expose] def constantState (s : Store Full Cell) :=
  let a := marked s rowsContext
  let b := marked a peelContext
  let c := marked b peelFlag
  let d := marked c parityFlag
  let e := marked d rationalView
  let f := marked e rationalViewFlag
  let g := marked f rationalEval
  let h := marked g rationalEvalFlag
  let i := marked h queryContext
  write i (publicAt sparseHeader) (tape (Survey.state .nil 0 0))

structure ConstantBlank (s : Store Full Cell) : Prop where
  rows : s (publicAt rowsContext)=[]
  peel : s (publicAt peelContext)=[]
  peelFlag : s (publicAt CofinalWinningRecoveryBootCm.peelFlag)=[]
  parity : s (publicAt parityFlag)=[]
  view : s (publicAt rationalView)=[]
  viewFlag : s (publicAt rationalViewFlag)=[]
  eval : s (publicAt rationalEval)=[]
  evalFlag : s (publicAt rationalEvalFlag)=[]
  query : s (publicAt queryContext)=[]
  sparse : s (publicAt sparseHeader)=[]

theorem constant_reached (s : Store Full Cell) (blank : ConstantBlank s) :
    ∃ work,constant.Exec s (constantState s) work := by
  let a := marked s rowsContext
  let b := marked a peelContext
  let c := marked b peelFlag
  let d := marked c parityFlag
  let e := marked d rationalView
  let f := marked e rationalViewFlag
  let g := marked f rationalEval
  let h := marked g rationalEvalFlag
  let i := marked h queryContext
  have ap (p : Tape) (off : publicAt p≠publicAt rowsContext) : a (publicAt p)=s (publicAt p) := marked_aside s _ _ off
  have bp (p : Tape) (h₁ : publicAt p≠publicAt rowsContext) (h₂ : publicAt p≠publicAt peelContext) :
      b (publicAt p)=s (publicAt p) := (marked_aside a _ _ h₂).trans (ap p h₁)
  have cp (p : Tape) (h₁ : publicAt p≠publicAt rowsContext) (h₂ : publicAt p≠publicAt peelContext)
      (h₃ : publicAt p≠publicAt peelFlag) : c (publicAt p)=s (publicAt p) := (marked_aside b _ _ h₃).trans (bp p h₁ h₂)
  have dp (p : Tape) (h₁ : publicAt p≠publicAt rowsContext) (h₂ : publicAt p≠publicAt peelContext)
      (h₃ : publicAt p≠publicAt peelFlag) (h₄ : publicAt p≠publicAt parityFlag) :
      d (publicAt p)=s (publicAt p) := (marked_aside c _ _ h₄).trans (cp p h₁ h₂ h₃)
  have first := set_blank s rowsContext (.bit true) blank.rows
  have second := set_blank a peelContext (.bit true) ((ap peelContext (by nofun)).trans blank.peel)
  have third := set_blank b peelFlag (.bit true) ((bp peelFlag (by nofun) (by nofun)).trans blank.peelFlag)
  have fourth := set_blank c parityFlag (.bit true) ((cp parityFlag (by nofun) (by nofun) (by nofun)).trans blank.parity)
  have readV : d (publicAt rationalView)=[] := (dp rationalView (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.view
  have fifth := set_blank d rationalView (.bit true) readV
  have readVf : e (publicAt rationalViewFlag)=[] := (marked_aside d _ _ (by nofun)).trans
    ((dp rationalViewFlag (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.viewFlag)
  have sixth := set_blank e rationalViewFlag (.bit true) readVf
  have readE : f (publicAt rationalEval)=[] := (marked_aside e _ _ (by nofun)).trans
    ((marked_aside d _ _ (by nofun)).trans ((dp rationalEval (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.eval))
  have seventh := set_blank f rationalEval (.bit true) readE
  have readEf : g (publicAt rationalEvalFlag)=[] := (marked_aside f _ _ (by nofun)).trans
    ((marked_aside e _ _ (by nofun)).trans ((marked_aside d _ _ (by nofun)).trans
      ((dp rationalEvalFlag (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.evalFlag)))
  have eighth := set_blank g rationalEvalFlag (.bit true) readEf
  have readQ : h (publicAt queryContext)=[] := (marked_aside g _ _ (by nofun)).trans
    ((marked_aside f _ _ (by nofun)).trans ((marked_aside e _ _ (by nofun)).trans ((marked_aside d _ _ (by nofun)).trans
      ((dp queryContext (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.query))))
  have ninth := set_blank h queryContext (.bit true) readQ
  have readS : i (publicAt sparseHeader)=[] := (marked_aside h _ _ (by nofun)).trans
    ((marked_aside g _ _ (by nofun)).trans ((marked_aside f _ _ (by nofun)).trans
      ((marked_aside e _ _ (by nofun)).trans ((marked_aside d _ _ (by nofun)).trans
        ((dp sparseHeader (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.sparse)))))
  have same : write i (publicAt sparseHeader) []=i := by
    funext p
    by_cases eq : p=publicAt sparseHeader
    · subst p
      exact (here _ _ _).trans readS.symm
    · exact away _ _ _ _ eq
  have last := pieces i sparseHeader (tape (Survey.state .nil 0 0)) []
  rw [same,List.append_nil] at last
  let beforeViews := (((first.seq second).seq third).seq fourth).seq fifth
  let beforeSurvey := (((beforeViews.seq sixth).seq seventh).seq eighth).seq ninth
  exact ⟨_,beforeSurvey.seq last⟩

theorem scratch_clear (s : Store Full Cell) (N : ℕ) (p : Pair.Port) :
    constantState (numericState s N) (.inr p)=s (.inr p) := by
  simp only [constantState,marked,write,ite_eq_right (by nofun : (.inr p : Full)≠publicAt rowsContext),
    ite_eq_right (by nofun : (.inr p : Full)≠publicAt peelContext),
    ite_eq_right (by nofun : (.inr p : Full)≠publicAt peelFlag),
    ite_eq_right (by nofun : (.inr p : Full)≠publicAt parityFlag),
    ite_eq_right (by nofun : (.inr p : Full)≠publicAt rationalView),
    ite_eq_right (by nofun : (.inr p : Full)≠publicAt rationalViewFlag),
    ite_eq_right (by nofun : (.inr p : Full)≠publicAt rationalEval),
    ite_eq_right (by nofun : (.inr p : Full)≠publicAt rationalEvalFlag),
    ite_eq_right (by nofun : (.inr p : Full)≠publicAt queryContext),
    ite_eq_right (by nofun : (.inr p : Full)≠publicAt sparseHeader)]
  exact numeric_aside s N _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    (by nofun) (by nofun) (by nofun) (by nofun)

theorem reached (m : Store Tape Cell) (N k : ℕ) (f : T) (big : 1<N)
    (modulus : m original=Compact.bin N) (blank : Blank m) :
    let start := bank m (CofinalCRTResidentContextsCm.output N N.size k f)
    let final := constantState (numericState (Block.fill Pair.Port start) N)
    ∃ work,block.Exec start (expose final) work := by
  intro start final
  let s := Block.fill Pair.Port start
  have old (p : Tape) (d₁ : publicAt p≠publicAt queryWidth) (d₂ : publicAt p≠publicAt tableWidth)
      (d₃ : publicAt p≠publicAt scalarWidth) (d₄ : publicAt p≠publicAt queryZeros) (d₅ : publicAt p≠publicAt regroupZeros)
      (d₆ : publicAt p≠publicAt scalarAcc) (d₇ : publicAt p≠publicAt scalarMod) (d₈ : publicAt p≠publicAt productMod)
      (d₉ : publicAt p≠publicAt rationalMod) (zero : m p=[]) : numericState s N (publicAt p)=[] :=
    (numeric_aside _ _ _ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉).trans zero
  have empty : ConstantBlank (numericState s N) := by
    constructor
    · exact old _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) blank.rowsContext
    · exact old _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) blank.peelContext
    · exact old _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) blank.peelFlag
    · exact old _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) blank.parityFlag
    · exact old _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) blank.rationalView
    · exact old _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) blank.rationalViewFlag
    · exact old _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) blank.rationalEval
    · exact old _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) blank.rationalEvalFlag
    · exact old _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) blank.queryContext
    · exact old _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) blank.sparseHeader
  obtain ⟨_,first⟩ := numeric_reached m N k f big modulus blank
  obtain ⟨_,second⟩ := constant_reached (numericState s N) empty
  have done : final=Block.fill Pair.Port (expose final) := by
    funext p
    rcases p with (_|p)
    · rfl
    · exact scratch_clear s N p
  have ran := first.seq second
  change (numeric.seq constant).Exec s final _ at ran
  rw [done] at ran
  exact ⟨_,BitTape.Mod.Mount.hide_exec ran⟩

end CofinalRecoveryBootExecCm

#print axioms CofinalRecoveryBootExecCm.numeric_reached
#print axioms CofinalRecoveryBootExecCm.reached
