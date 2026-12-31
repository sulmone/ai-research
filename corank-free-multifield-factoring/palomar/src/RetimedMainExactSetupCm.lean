module

public import RetimedMainNoiseBookCm
public import RetimedMainNoiseInstallCm
public import RetimedMainNoiseResidentCm
public import RetimedMainSigmaNumbersCm

@[expose] public section

/-! The cofinal Main setup can keep its existing numeric geometry
and probe horizon. Only its coefficient width changes to the exact
retimed law, before the first live field draw. -/
noncomputable section
namespace RetimedMainExactSetupCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (tape)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open BitYSetup.Field (baseForm)
open RoughInitializedSetupPacket (Accepted)
open MainInternalChildLoop (Outcome)
open FairStoppedSuffix FairStoppedSuffix.Reader

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 3300000

def sigma (N : ℕ) (B : ℚ) := Wave3GPrivateTenMainInputs.sigma N B

def readyBank (N n h fields A fuel : ℕ) (B : ℚ) (built : T) : Store FreshSetupPhaseCm.Tape Cell :=
  let u := T.pair (.lam BitYBaseCalls.initBody) (FreshSeedMountCm.config n built)
  let addr := ScanReader.buffer (FreshAddressTapeCm.header N h) []
  let seed := RetimedMainNoiseAddressCm.seed (sigma N B) N n u
  FreshSetupPhaseCm.bank (AddressPoolCm.bank (TreeIO.state addr true) seed fields [])
    (ProbeBookEntryCm.inputPrefix N n A) fuel

theorem installed (N n h fields A fuel : ℕ) (B : ℚ) (built : T) :
    let old := SetupFromGeometryCm.readyBank N n h fields A fuel built
    let u := T.pair (.lam BitYBaseCalls.initBody) (FreshSeedMountCm.config n built)
    RetimedMainNoiseInstallCm.patch.Exec
      (RetimedMainNoiseInstallCm.bank old (tape (num (sigma N B))) [] [])
      (RetimedMainNoiseInstallCm.bank (readyBank N n h fields A fuel B built) (tape (num (sigma N B))) [] [])
      (RetimedMainNoiseInstallCm.price (sigma N B) N n u) := by
  intro old u
  have ran := RetimedMainNoiseInstallCm.mounted old (sigma N B) N n u rfl
  have same : RetimedMainNoiseInstallCm.replace old
      (tape (RetimedMainNoiseAddressCm.seed (sigma N B) N n u)) = readyBank N n h fields A fuel B built := by
    funext i
    rcases i with ((p | (_ | b)) | (_ | b))
    · cases p <;> rfl
    · rfl
    · cases b <;> rfl
    · rfl
    · cases b <;> rfl
  rw [same] at ran
  exact ran

theorem geometry (q : Stage3NumericMountCm.Query) (a : q.degreeNumerator = 409)
    (b : q.degreeDenominator = 500) :
    Stage3NumericMountCm.degree q - 2 + 2 = Wave3GPrivateTenMainInputs.degree q.N ∧
      Stage3NumericMountCm.height q = Wave3GPrivateTenMainInputs.fieldHeight q.N := by
  obtain ⟨d,h⟩ := Stage3NumericMountCm.exact_geometry q
  rw [a,b] at d h
  have eq : Stage3NumericMountCm.degree q = Wave3GPrivateTenMainInputs.degree q.N := by
    simpa only [Wave3GPrivateTenMainInputs.degree, Wave3GPrivateTenMainInputs.δ,
      TenScreenSchedule.delta_10, Nat.cast_ofNat] using d
  have atLeast : 2 ≤ Wave3GPrivateTenMainInputs.degree q.N :=
    (show 2 ≤ 3 by decide).trans (ActualFieldDegree.rounding _).2.1
  refine ⟨by rw [eq, Nat.sub_add_cancel atLeast], ?_⟩
  simpa only [Wave3GPrivateTenMainInputs.fieldHeight, Wave3GPrivateTenMainInputs.δ,
    TenScreenSchedule.delta_10, Nat.cast_ofNat] using h

/-- At the reached rational address the live coefficient draw is the
same finite law and has the same actual degree as the analytic Main law. -/
theorem coefficient_law {N n Q r : ℕ} [NeZero N] (B : ℚ)
    (large : 64≤N.size) (degree : n+2=Wave3GPrivateTenMainInputs.degree N)
    (pay : Outcome N (Accepted n) → ℝ) :
    (RetimedMainNoiseSlotCm.reader (sigma N B) N n Q r).mean pay =
      (OriginalFiniteCoefficientLaw.vectors (sigma N B) N.size
        (Wave3GPrivateTenMainInputs.sigma_pos B large) ((by decide : 0<64).trans_le large)
        (Wave3GPrivateTenMainInputs.degree N)).mean
        (fun xs => pay (SharedRootDrawCm.result (baseForm N n) Q r xs)) := by
  rw [←degree]
  exact RetimedMainNoiseSlotCm.reader_mean (sigma N B) N n Q r
    (Wave3GPrivateTenMainInputs.sigma_pos B large) ((by decide : 0<64).trans_le large) pay

end RetimedMainExactSetupCm

#print axioms RetimedMainExactSetupCm.installed
#print axioms RetimedMainExactSetupCm.geometry
#print axioms RetimedMainExactSetupCm.coefficient_law
