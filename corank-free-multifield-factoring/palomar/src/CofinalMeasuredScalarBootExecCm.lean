/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalRecoveryBootExecCm
public import CofinalWinningMeasuredBootCm
public import Batteries.Tactic.OpenPrivate
import all CofinalRecoveryBootExecCm
import all CofinalWinningMeasuredBootCm
public import CofinalWinningRecoveryBootCm
import all CofinalWinningRecoveryBootCm

public section

/-! Match the scalar-only boot after the measured radix initializer.
The copied modulus keeps its original bit width, and `scalarAcc` is
seeded with the resident shared class norm `seedA` (`seedA < N`) padded
to `N.size` bits (`Pick.Scalar.num N.size seedA`). -/
noncomputable section
namespace CofinalMeasuredScalarBootExecCm

open BitTape BitXCode
open TreeIO (tape)
open CofinalPrepareReceiptsCm (Tape)
open CofinalWinningRecoveryBootCm (Port Full original scalarWidth scalarMod productMod rationalMod scalarAcc)
open CofinalRecoveryBootExecCm (write here away constantState ConstantBlank constant_reached expose)
open CofinalWinningRecoveryBootCm (publicAt constant)
open private scratch padPort padLink from CofinalWinningRecoveryBootCm
open private width link select seedSelect seedLink decodeSeedPort decodeSeedLink
  seedProject moveSeed decodeSeed clearSeed inner from CofinalWinningMeasuredBootCm
open private copy_exec copy_modulus from CofinalRecoveryBootExecCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9800000
set_option synthInstance.maxSize 176000

local instance : DecidableEq Full := Classical.decEq _

@[expose] def numericState (s : Store Full Cell) (N seedA : ℕ) :=
  let w := write s (publicAt scalarWidth) (tape (num N.size))
  let u := write w (publicAt scalarAcc) (Pick.Scalar.num N.size seedA)
  let d := write u (publicAt scalarMod) (Compact.bin N)
  let e := write d (publicAt productMod) (Compact.bin N)
  write e (publicAt rationalMod) (Compact.bin N)

theorem aside (s : Store Full Cell) (N seedA : ℕ) (p : Full)
    (w : p ≠ publicAt scalarWidth) (u : p ≠ publicAt scalarAcc)
    (d : p ≠ publicAt scalarMod) (e : p ≠ publicAt productMod) (r : p ≠ publicAt rationalMod) :
    numericState s N seedA p = s p := by
  simp only [numericState, write, ite_eq_right w, ite_eq_right u, ite_eq_right d, ite_eq_right e, ite_eq_right r]

structure Blank (m : Store Port Cell) : Prop where
  width : m (.inl scalarWidth) = []
  acc : m (.inl scalarAcc) = []
  modulus : m (.inl scalarMod) = []
  product : m (.inl productMod) = []
  rational : m (.inl rationalMod) = []
  constants : ConstantBlank (Block.fill Pair.Port m)

private theorem width_exec (m : Store Port Cell) (N k : ℕ) (f : T)
    (read : m (.inr ()) = tape (CofinalCRTResidentContextsCm.output N N.size k f))
    (blank : m (.inl scalarWidth) = []) :
    let s := Block.fill Pair.Port m
    width.Exec s (write s (publicAt scalarWidth) (tape (num N.size)))
      (ResidentTreeProjectionCm.fee [false, true, false] (CofinalCRTResidentContextsCm.output N N.size k f)) := by
  intro s
  have ran := ResidentTreeProjectionCm.run [false, true, false] (CofinalCRTResidentContextsCm.output N N.size k f)
  rw [CofinalMeasuredRadixBootCm.matched_width] at ran
  apply link.subrun ran
  · rintro (p | i)
    · cases p <;> rfl
    · cases i
      · exact read.symm
      · exact blank.symm
  · rintro (p | i)
    · cases p <;> exact (away s (publicAt scalarWidth) (scratch _) (tape (num N.size)) (by nofun)).symm
    · cases i
      · exact ((away s (publicAt scalarWidth) (.inl (.inr ())) (tape (num N.size)) (by nofun)).trans read).symm
      · exact (here _ _ _).symm
  · intro i off
    have apart : i ≠ publicAt scalarWidth := by
      intro e
      subst i
      cases (off.symm.trans (link.forward (.inr true) (publicAt scalarWidth) rfl))
    exact (away _ _ _ _ apart).symm

private theorem seedProject_exec (s : Store Full Cell) (seedModel : T) (seedA : ℕ)
    (seedPath : RunBandPlanCm.follow [false, true, false, false] seedModel = num seedA)
    (read : s (publicAt CofinalWinningMeasuredBootCm.seedSource) = tape seedModel)
    (blank : s (publicAt scalarAcc) = [])
    (scratchBlank : ∀ p : Pair.Port, s (scratch p) = []) :
    seedProject.Exec s (write s (publicAt scalarAcc) (tape (num seedA)))
      (ResidentTreeProjectionCm.fee [false, true, false, false] seedModel) := by
  have ran := ResidentTreeProjectionCm.run [false, true, false, false] seedModel
  rw [seedPath] at ran
  apply seedLink.subrun ran
  · rintro (p | i)
    · cases p <;> exact (scratchBlank _).symm
    · cases i
      · exact read.symm
      · exact blank.symm
  · rintro (p | i)
    · cases p <;> exact ((away s (publicAt scalarAcc) (scratch _) (tape (num seedA)) (by nofun)).trans
        (scratchBlank _)).symm
    · cases i
      · exact ((away s (publicAt scalarAcc) (publicAt CofinalWinningMeasuredBootCm.seedSource)
          (tape (num seedA)) (by nofun)).trans read).symm
      · exact (here _ _ _).symm
  · intro i off
    have apart : i ≠ publicAt scalarAcc := by
      intro e
      subst i
      cases (off.symm.trans (seedLink.forward (.inr true) (publicAt scalarAcc) rfl))
    exact (away _ _ _ _ apart).symm

private theorem decodeSeed_exec (s : Store Full Cell) (seedA : ℕ)
    (hx : s (scratch .x) = tape (num seedA))
    (harg : s (scratch .arg) = [])
    (hacc : s (publicAt scalarAcc) = [])
    (hsec : s (scratch .second) = []) :
    ∃ work, decodeSeed.Exec s (write s (publicAt scalarAcc) (Compact.bin seedA)) work := by
  have ran := TreeNumericPortCm.exec false (num seedA) seedA rfl
  refine ⟨_, decodeSeedLink.subrun ran ?_ ?_ ?_⟩
  · intro p
    cases p
    · exact hx.symm
    · exact harg.symm
    · exact hacc.symm
    · exact hsec.symm
  · intro p
    cases p
    · exact ((away s (publicAt scalarAcc) (scratch .x) (Compact.bin seedA) (by nofun)).trans hx).symm
    · exact ((away s (publicAt scalarAcc) (scratch .arg) (Compact.bin seedA) (by nofun)).trans harg).symm
    · exact (here _ _ _).symm
    · exact ((away s (publicAt scalarAcc) (scratch .second) (Compact.bin seedA) (by nofun)).trans hsec).symm
  · intro i off
    have apart : i ≠ publicAt scalarAcc := by
      intro e
      subst i
      cases (off.symm.trans (decodeSeedLink.forward .first (publicAt scalarAcc) rfl))
    exact (away _ _ _ _ apart).symm

private theorem padSeed_exec (s : Store Full Cell) (N seedA : ℕ) (seedFit : seedA < N)
    (hMod : s (scratch .arg) = Compact.bin N)
    (hVal : s (publicAt scalarAcc) = Compact.bin seedA) :
    ((padLink true).subcall PrePad.block).Exec s
      (write (write s (scratch .arg) []) (publicAt scalarAcc) (Pick.Scalar.num N.size seedA))
      (5 * N.size + 10) := by
  have pre := PrePad.exec seedFit
  rw [← BitTape.Mod.Update.low_eq] at pre
  apply (padLink true).subrun pre
  · intro b
    cases b
    · exact hMod.symm
    · exact hVal.symm
  · intro b
    cases b
    · exact ((away _ _ _ _ (by nofun)).trans (here _ _ _)).symm
    · exact (here _ _ _).symm
  · intro p off
    have noArg : p ≠ scratch .arg := by
      intro h
      subst p
      cases (off.symm.trans ((padLink true).forward false (scratch .arg) rfl))
    have noAcc : p ≠ publicAt scalarAcc := by
      intro h
      subst p
      cases (off.symm.trans ((padLink true).forward true (publicAt scalarAcc) rfl))
    exact ((away _ _ _ _ noAcc).trans (away _ _ _ _ noArg)).symm

private theorem write_idem (s : Store Full Cell) (p : Full) (v₁ v₂ : List Cell) :
    write (write s p v₁) p v₂ = write s p v₂ := by
  funext i
  by_cases h : i = p <;> simp [write, h]

private theorem write_same_eq (s : Store Full Cell) (p : Full) (h : s p = []) :
    write s p [] = s := by
  funext i
  by_cases hi : i = p
  · subst hi; simp [write, h]
  · simp [write, hi]

theorem reached (m : Store Port Cell) (N k : ℕ) (f : T) (_big : 1 < N)
    (seedModel : T) (seedA : ℕ) (seedFit : seedA < N)
    (seedPath : RunBandPlanCm.follow [false, true, false, false] seedModel = num seedA)
    (seedRead : m (.inl CofinalWinningMeasuredBootCm.seedSource) = tape seedModel)
    (modulus : m (.inl original) = Compact.bin N)
    (packet : m (.inr ()) = tape (CofinalCRTResidentContextsCm.output N N.size k f)) (blank : Blank m) :
    let start := Block.fill Pair.Port m
    let endState := constantState (numericState start N seedA)
    ∃ work, CofinalWinningMeasuredBootCm.scalar.Exec m (expose endState) work := by
  intro start endState
  let w := write start (publicAt scalarWidth) (tape (num N.size))
  have wScratch : ∀ p : Pair.Port, w (scratch p) = [] := fun p => away start _ _ _ (by nofun)
  have wSeedSrc : w (publicAt CofinalWinningMeasuredBootCm.seedSource) = tape seedModel :=
    (away start _ _ _ (by nofun)).trans seedRead
  have wAccBlank : w (publicAt scalarAcc) = [] := (away start _ _ _ (by nofun)).trans blank.acc
  have a := width_exec m N k f packet blank.width
  -- Step 1: project `num seedA` from `seedSource` to `scalarAcc`
  let s1 := write w (publicAt scalarAcc) (tape (num seedA))
  have b1 := seedProject_exec w seedModel seedA seedPath wSeedSrc wAccBlank wScratch
  -- Step 2: move `tape (num seedA)` from `scalarAcc` to `scratch .x`
  let s2 := write w (scratch .x) (tape (num seedA))
  have b2 : moveSeed.Exec s1 s2 (4 * (tape (num seedA)).length + 7) := by
    apply Block.move_exec (publicAt scalarAcc) (scratch .x) (by nofun) (here w _ _)
      ((away w _ _ _ (by nofun)).trans (wScratch .x))
    · exact ((away w _ _ _ (by nofun)).trans wAccBlank)
    · exact here w _ _
    · intro i hi1 hi2
      exact (away w _ _ _ hi1).trans (away w _ _ _ hi2).symm
  -- Step 3: decode `tape (num seedA)` at `scratch .x` into `Compact.bin seedA` at `scalarAcc`
  let s3 := write s2 (publicAt scalarAcc) (Compact.bin seedA)
  obtain ⟨_, b3⟩ := decodeSeed_exec s2 seedA
    (here w _ _)
    ((away w _ _ _ (by nofun)).trans (wScratch .arg))
    ((away w _ _ _ (by nofun)).trans wAccBlank)
    ((away w _ _ _ (by nofun)).trans (wScratch .second))
  -- Step 4: clear `scratch .x` back to `[]`
  let s4 := write w (publicAt scalarAcc) (Compact.bin seedA)
  have b4 : clearSeed.Exec s3 s4 ((tape (num seedA)).length + 2) := by
    apply Block.clear_exec (scratch .x)
      ((away s2 _ _ _ (by nofun)).trans (here w _ _))
      ((away w _ _ _ (by nofun)).trans (wScratch .x))
    intro i hi
    by_cases hAcc : i = publicAt scalarAcc
    · subst i; simp [write]
    · simp [s2, write, hAcc, hi]
  -- Step 5: copy modulus `Compact.bin N` to `scratch .arg`
  have s4Orig : s4 (publicAt original) = Compact.bin N :=
    (away w _ _ _ (by nofun)).trans ((away start _ _ _ (by nofun)).trans modulus)
  have s4Arg : s4 (scratch .arg) = [] := (away w _ _ _ (by nofun)).trans (wScratch .arg)
  let s5 := write s4 (scratch .arg) (Compact.bin N)
  have b5 := copy_modulus s4 N s4Orig s4Arg
  -- Step 6: pad `Compact.bin seedA` against `Compact.bin N` into `Pick.Scalar.num N.size seedA`
  let u := write w (publicAt scalarAcc) (Pick.Scalar.num N.size seedA)
  have b6raw := padSeed_exec s5 N seedA seedFit (here s4 _ _)
    ((away s4 _ _ _ (by nofun)).trans (here w _ _))
  have s5Finish : write (write s5 (scratch .arg) []) (publicAt scalarAcc) (Pick.Scalar.num N.size seedA) = u := by
    have hClearArg : write s5 (scratch .arg) [] = s4 := by
      rw [show s5 = write s4 (scratch .arg) (Compact.bin N) from rfl, write_idem, write_same_eq s4 _ s4Arg]
    rw [hClearArg]
    exact write_idem w (publicAt scalarAcc) (Compact.bin seedA) (Pick.Scalar.num N.size seedA)
  rw [s5Finish] at b6raw
  -- Step 7: copy modulus to scalarMod, productMod, rationalMod
  let d := write u (publicAt scalarMod) (Compact.bin N)
  let e := write d (publicAt productMod) (Compact.bin N)
  have source : w (publicAt original) = Compact.bin N := (away start _ _ _ (by nofun)).trans modulus
  have mod1 := copy_exec u original scalarMod (by nofun) ((away w _ _ _ (by nofun)).trans
    ((away start _ _ _ (by nofun)).trans blank.modulus))
  have readU : u (publicAt original) = Compact.bin N := (away _ _ _ _ (by nofun)).trans source
  rw [readU] at mod1
  have mod2 := copy_exec d original productMod (by nofun) ((away u _ _ _ (by nofun)).trans
    ((away w _ _ _ (by nofun)).trans ((away start _ _ _ (by nofun)).trans blank.product)))
  have readD : d (publicAt original) = Compact.bin N := (away _ _ _ _ (by nofun)).trans readU
  rw [readD] at mod2
  have mod3 := copy_exec e original rationalMod (by nofun) ((away d _ _ _ (by nofun)).trans
    ((away u _ _ _ (by nofun)).trans ((away w _ _ _ (by nofun)).trans
      ((away start _ _ _ (by nofun)).trans blank.rational))))
  have readE : e (publicAt original) = Compact.bin N := (away _ _ _ _ (by nofun)).trans readD
  rw [readE] at mod3
  have empty (p : Full) (h₁ : p ≠ publicAt scalarWidth) (h₂ : p ≠ publicAt scalarAcc)
      (h₃ : p ≠ publicAt scalarMod) (h₄ : p ≠ publicAt productMod) (h₅ : p ≠ publicAt rationalMod)
      (read : start p = []) : numericState start N seedA p = [] :=
    (aside _ _ _ _ h₁ h₂ h₃ h₄ h₅).trans read
  have old := blank.constants
  have clean : ConstantBlank (numericState start N seedA) := by
    constructor
    · exact empty _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) old.rows
    · exact empty _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) old.peel
    · exact empty _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) old.peelFlag
    · exact empty _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) old.parity
    · exact empty _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) old.view
    · exact empty _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) old.viewFlag
    · exact empty _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) old.eval
    · exact empty _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) old.evalFlag
    · exact empty _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) old.query
    · exact empty _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) old.sparse
  obtain ⟨_, decorated⟩ := constant_reached (numericState start N seedA) clean
  have ran := ((((((((((a.seq b1).seq b2).seq b3).seq b4).seq b5).seq b6raw).seq mod1).seq mod2).seq mod3).seq decorated)
  have finish : endState = Block.fill Pair.Port (expose endState) := by
    funext i
    rcases i with (_ | p)
    · rfl
    · change constantState (numericState start N seedA) (.inr p) = []
      simp only [constantState, CofinalRecoveryBootExecCm.marked, write,
        ite_eq_right (by nofun : (.inr p : Full) ≠ publicAt CofinalWinningRecoveryBootCm.rowsContext),
        ite_eq_right (by nofun : (.inr p : Full) ≠ publicAt CofinalWinningRecoveryBootCm.peelContext),
        ite_eq_right (by nofun : (.inr p : Full) ≠ publicAt CofinalWinningRecoveryBootCm.peelFlag),
        ite_eq_right (by nofun : (.inr p : Full) ≠ publicAt CofinalWinningRecoveryBootCm.parityFlag),
        ite_eq_right (by nofun : (.inr p : Full) ≠ publicAt CofinalWinningRecoveryBootCm.rationalView),
        ite_eq_right (by nofun : (.inr p : Full) ≠ publicAt CofinalWinningRecoveryBootCm.rationalViewFlag),
        ite_eq_right (by nofun : (.inr p : Full) ≠ publicAt CofinalWinningRecoveryBootCm.rationalEval),
        ite_eq_right (by nofun : (.inr p : Full) ≠ publicAt CofinalWinningRecoveryBootCm.rationalEvalFlag),
        ite_eq_right (by nofun : (.inr p : Full) ≠ publicAt CofinalWinningRecoveryBootCm.queryContext),
        ite_eq_right (by nofun : (.inr p : Full) ≠ publicAt CofinalWinningRecoveryBootCm.sparseHeader)]
      exact aside start N seedA _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
  change inner.Exec start endState _ at ran
  rw [finish] at ran
  exact ⟨_, BitTape.Mod.Mount.hide_exec ran⟩

end CofinalMeasuredScalarBootExecCm

#print axioms CofinalMeasuredScalarBootExecCm.reached
