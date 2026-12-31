/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainSlotAvailabilityCm
public import CofinalRetimedMaskCm
public import BitOrderedBaseSeed
public import Batteries.Tactic.OpenPrivate
import all BitOrderedBaseSeed
public import OriginalRationalFieldExecution
import all OriginalRationalFieldExecution
public import CofinalIdealWinningFloorCm
import all CofinalIdealWinningFloorCm

public section

/-! Read the mask at the exact last accepted Main field. -/
noncomputable section
namespace CofinalMainPoolAdmissionCm

open BitTape Filter Finset FiniteExpectation
open FairStoppedSuffix FairStoppedSuffix.Reader
open FifthIncoming
open PhysicalRationalBits (primeWord offsetWord primeWord_eq offsetWord_eq)
open OriginalRationalFieldDraw (primeSupport)
open RoughRationalPacketPrefix (readFirst readBits)
open GuardedPublicDependency (guardUnit)
open MainInternalChildLoop (Outcome)
open CofinalRetimedFieldLawCm (Raw rawOf)
open CofinalMainPoolLawCm (selectReader accepts)
open Wave3GPrivateTenMainInputs (fieldHeight degree law)
open CofinalIdealGenusFloorCm (uniformWords uniformWords_mean)
open CofinalIdealWinningFloorCm (Word)
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenReachedErasure (harmonicLoss harmonicBudget budget_identity)
open private offsetSupported from OriginalRationalFieldExecution
open private word_avg from CofinalIdealWinningFloorCm
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8100000

private theorem first_support {k n q : ℕ} (candidate : RoughRationalPacketPrefix.Bits k→Option ℕ)
    {bits tail : List Bool} (seen : readFirst candidate n bits=some (some q,tail)) :
    ∃ x,candidate x=some q := by
  induction n generalizing bits with
  | zero => cases seen
  | succ n ih =>
    unfold readFirst at seen
    cases h : readBits k bits with
    | none => simp [h] at seen
    | some first =>
      obtain ⟨x,rest⟩ := first
      cases choice : candidate x with
      | none => exact ih (by simpa only [h,Option.bind_some,choice] using seen)
      | some a =>
        simp only [h,Option.bind_some,choice,Option.some.injEq,Prod.mk.injEq] at seen
        exact ⟨x,choice.trans (congrArg some seen.1)⟩

theorem address {N M Q r : ℕ} [NeZero N] {bits tail : List Bool}
    (prime : ∀ p,NativeLiteralPrimeTest.test p=true ↔ p.Prime)
    (seen : (FreshAddressTapeCm.reader N M).read bits=some (.row (Q,r),tail)) :
    Q∈fieldPrimes M ∧ r∈offsets M ∧ IsUnit (Q:ZMod N) := by
  rw [FreshAddressTapeCm.reader,RoughRationalPacketPrefix.read_eq] at seen
  unfold RoughRationalPacketPrefix.run at seen
  cases qRead : readFirst (primeWord NativeLiteralPrimeTest.test M) (N.size^3) bits with
  | none => simp [qRead] at seen
  | some first =>
    obtain ⟨q,rest⟩ := first
    rw [qRead] at seen
    cases q with
    | none => simp at seen
    | some actualQ =>
      simp only [Option.bind_some] at seen
      cases guard : guardUnit (actualQ:ZMod N) with
      | error e => cases e <;> simp [guard,PhysicalFieldSetup.stopFailure] at seen
      | ok u =>
        rw [guard] at seen
        cases rRead : readFirst (offsetWord M) (N.size^2) rest with
        | none => simp [rRead] at seen
        | some second =>
          obtain ⟨shift,finish⟩ := second
          cases shift with
          | none => simp [rRead] at seen
          | some actualR =>
            rw [rRead,Option.map_some] at seen
            have rows : Outcome.row (actualQ,actualR)= (.row (Q,r) : Outcome N (ℕ×ℕ)) :=
              congrArg Prod.fst (Option.some.inj seen)
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Outcome.row.inj rows)
            obtain ⟨x,hx⟩ := first_support (primeWord NativeLiteralPrimeTest.test M) qRead
            obtain ⟨y,hy⟩ := first_support (offsetWord M) rRead
            rw [primeWord_eq _ prime] at hx
            rw [offsetWord_eq] at hy
            exact ⟨((primeSupport M _ _).mp hx).1,offsetSupported M _ _ hy,
              u.property ▸ u.val.isUnit⟩

@[expose] def field (N n fields : ℕ) [NeZero N] (B : ℚ) :=
  selectReader N n (RetimedMainExactSetupCm.sigma N B) fields

@[expose] def tapeOf (x : Raw) : PhysicalRootedLaw.Tape := ⟨x.1,x.2⟩

private theorem tape_compat (z : PhysicalRootedLaw.Tape) : tapeOf (rawOf z)=z := by
  cases z
  rfl

@[expose] def onWord {N n fields : ℕ} [NeZero N] (B : ℚ) (exclusions : PhysicalRootedLaw.Tape→Mask N) (bits : List Bool) : Mask N :=
  match (field N n fields B).read bits with
  | some (some sample,_)=>exclusions (tapeOf sample)
  | _=>fun _ _=>False

theorem exact_harmonic {N n fields fuel : ℕ} [NeZero N] (B : ℚ)
    (exclusions : PhysicalRootedLaw.Tape→Mask N) (fits : (field N n fields B).depth ≤ fuel) :
    harmonicBudget (uniformWords fuel) (fun w=>onWord (n:=n) (fields:=fields) B exclusions (List.ofFn w))=
      (field N n fields B).mean (fun out=>out.elim 0 (fun row=>harmonicLoss (exclusions (tapeOf row)))) := by
  let R := field N n fields B
  let pay := fun (x : Option Raw)=>x.elim 0 (fun row=>harmonicLoss (exclusions (tapeOf row)))
  let wordPay : List Bool→ℝ := fun bits=>match R.read bits with
    | none=>0 | some (x,_)=>pay x
  have actual : uniform fuel wordPay=R.mean pay := by
    have right := Reader.uniform_suffix R fuel 0 fits (fun x _=>pay x)
    rw [Nat.add_zero] at right
    have meanEq : R.mean (fun x=>uniform 0 (fun _=>pay x))=R.mean pay := by
      apply congrArg R.mean
      funext x
      rfl
    refine Eq.trans ?_ (right.trans meanEq)
    apply congrArg (uniform fuel)
    funext bits
    unfold wordPay
    cases R.read bits with
    | none => rfl
    | some hit =>
      cases hit
      rfl
  rw [←budget_identity,uniformWords_mean]
  calc
    _ = ReachedProductMeanDraft.avg (fun w : Word fuel=>wordPay (List.ofFn w)) := by
      apply congrArg ReachedProductMeanDraft.avg
      funext w
      unfold onWord wordPay R
      cases (field N n fields B).read (List.ofFn w) with
      | none => simp [harmonicLoss]
      | some hit =>
        rcases hit with ⟨out,suffix⟩
        cases out with
        | none => simp [harmonicLoss,pay]
        | some sample => rfl
    _ = uniform fuel wordPay := (word_avg fuel wordPay).symm
    _ = _ := actual

theorem priced (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N],∀ (B : ℚ) (n fields fuel : ℕ) (large : 64 ≤ N.size)
      (env : 0<envSize (fieldHeight N)) (exclusions : PhysicalRootedLaw.Tape→Mask N),
      Odd N → MainPrivateGenusLimit.Rough N → 4 ≤ fieldHeight N →
      n+2=degree N → n+2 ≤ N.size → (field N n fields B).depth ≤ fuel →
      harmonicBudget (uniformWords fuel) (fun w=>onWord (n:=n) (fields:=fields) B exclusions (List.ofFn w))≤
        2*harmonicBudget (law N B large env) exclusions := by
  filter_upwards [CofinalMainSlotAvailabilityCm.fibre] with N available
  intro nz B n fields fuel large env exclusions odd rough fit dn dim fits
  let seed := BitOrderedBaseSeed.seed N n (fieldHeight N) odd fit
  let payoff := fun (sample : Raw)=>harmonicLoss (exclusions (tapeOf sample))
  have nonnegative (sample : Raw) : 0 ≤ payoff sample := by
    unfold payoff harmonicLoss
    exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>by split <;> positivity))
  have grh' : CharacterAbel.GRH := Link1AcceptedClosure.production_character_grh grh
  have prime := NativeLiteralPrimeTest.correct rh grh'
  have can (Q r : ℕ) (found : RoughFieldProbeComposition.Reached
      (FreshAddressTapeCm.reader N (fieldHeight N)) (.row (Q,r))) :
      (1/2:ℝ) ≤ accepts N n (RetimedMainExactSetupCm.sigma N B) Q r := by
    obtain ⟨bits,tail,seen⟩ := found
    obtain ⟨hQ,hr,unit⟩ := address prime seen
    exact available odd rough B n Q r dim seed.base hQ hr unit rfl
  rw [exact_harmonic B exclusions fits,←budget_identity]
  have loss := CofinalMainPoolLawCm.priced (fields := fields) B large dn prime env payoff nonnegative can
  simpa only [field, payoff, tape_compat] using loss

end CofinalMainPoolAdmissionCm

#print axioms CofinalMainPoolAdmissionCm.address
#print axioms CofinalMainPoolAdmissionCm.exact_harmonic
#print axioms CofinalMainPoolAdmissionCm.priced
