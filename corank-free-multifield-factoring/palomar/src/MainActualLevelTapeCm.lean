module

public import MainLevelTapeNumbersCm
public import RetimedMainTableCm
public import BitYPreCoeff
public import BitYSetupDecision
public import Batteries.Tactic.OpenPrivate
import all MainLevelTapeNumbersCm
import all BitYPreCoeff
import all BitYSetupDecision
public import BitAuxiliaryNumberSchedule
import all BitAuxiliaryNumberSchedule
public import BitSeedSelection
import all BitSeedSelection

public section

/-! The resident MainRetimedCutRecurrenceCm.level closure serializes each Main frame from saved
binary N and B at the requested MainRetimedCutRecurrenceCm.level, using the common walker format. -/
noncomputable section
namespace MainActualLevelTapeCm

open BitXCode BitYCost BitYFeasible BitYSeed
open MainLevelTapeNumbersCm (Input input room config B indexFast)
open MainRetimedCutRecurrenceCm (plan)
open RetimedMainCallbackCm (Plan)
open RetimedMainTableCm (levelTree level_repr)
open FifthOwnRationalPopulation (rationalCutoff rationalBits)
open RoutedSourceTransaction (algebraicCap candidateCap)
open FifthPrintedStoppedSource (rawFromInverse)
open private argN argA argB argJ timeFast floorFast thresholdFast rounded nextFast from MainLevelTapeNumbersCm
open private floor_bound from MainLevelTapeNumbersCm
open private ceil_cast from BitAuxiliaryNumberSchedule
open private mainLevel_eq mainTime_eq from BitSeedSelection
open private mainLevel_eq mainTime_eq from BitSeedSelection

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5100000

private theorem rootIndex : Bounded input room (fun s => MainRetimedCutRecurrenceCm.level s.N (B s) 1) := by
  have top : Bounded input room (fun s => MainRetimedCutRecurrenceCm.level s.N (B s) 0) :=
    ⟨(BitYSeed.top argN).num.eq (fun s => mainLevel_eq s.live 0),
      (BitYSeed.top argN).small.mono (fun s => (mainLevel_eq s.live 0).ge)⟩
  refine ⟨?_,?_⟩
  · exact (nextFast id Fast.input (fun _ => 0) _ (.const 0) top (fun _ => rfl)).eq fun s =>
      MainLevelTapeNumbersCm.next_eq s 0
  · exact (argN.width.add ((Small.const 100).mul (timeFast.small.add (.const 1)))).mono
      fun s => MainLevelTapeNumbersCm.level_bound s 1

private theorem notBit {p : Input → Bool} (yes : Fast input room (fun s => T.bit (p s))) :
    Fast input room (fun s => T.bit (!p s)) := by
  obtain ⟨code,fee,small,run⟩ := yes
  refine ⟨.branch code (.literal (.bit true)) (.literal (.bit false)),_,small.add (.const 2),?_⟩
  intro s ρ
  have read := run s ρ
  change Within code (.pair (input s) ρ) (T.bit (p s)) (fee s) at read
  change Within (T.branch code (.literal (.bit true)) (.literal (.bit false)))
    (.pair (input s) ρ) (T.bit (!p s)) (fee s+2)
  cases b : p s <;> rw [b] at read
  · exact Within.no read Within.literal
  · exact Within.yes read Within.literal

private theorem flag_eq (s : Input) : BitPrivateNumberSchedule.high s.N (MainRetimedCutRecurrenceCm.level s.N (B s) s.j) =
    !(decide (MainRetimedCutRecurrenceCm.level s.N (B s) s.j ≤ NativeLateMainSchedule.threshold s.N)) := by
  let e := MainRetimedCutRecurrenceCm.level s.N (B s) s.j
  have semantic : BitPrivateNumberSchedule.high s.N e = true ↔ NativeLateMainSchedule.threshold s.N < e :=
    BitPrivateNumberSchedule.high_iff s.live e
  change BitPrivateNumberSchedule.high s.N e = !(decide (e ≤ NativeLateMainSchedule.threshold s.N))
  by_cases low : e ≤ NativeLateMainSchedule.threshold s.N
  · have no : BitPrivateNumberSchedule.high s.N e ≠ true := fun h => (not_lt_of_ge low) (semantic.mp h)
    simp [low,no]
  · simp [low,semantic.mpr (lt_of_not_ge low)]

private theorem rationalFast : Num input room (fun s => rationalCutoff s.N) := by
  have bits := rounded (fun _ => 1024) (fun _ => 1) (.const _) (.const _) (fun _ => by decide)
  have enough : Small room (fun s => MainRetimedCutRecurrenceCm.base s.N 1024) := by
    apply (((Small.const 1300).mul timeFast.small).add (.const 1)).mono
    intro s
    unfold MainRetimedCutRecurrenceCm.base
    apply Nat.ceil_le.mpr
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℚ) (FifthWindowCase.timeBits s.N)]
  apply ((Num.const 2).pow (bits.eq fun _ => by norm_num [ScheduledThresholdCm.coefficient]) enough).eq
  intro s
  unfold MainRetimedCutRecurrenceCm.base rationalCutoff rationalBits
  rw [←ceil_cast,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]
  norm_num

private theorem inverses (q : ℚ) (a b : ℕ) (positive : 0<b) (bound : a≤3*b)
    (eq : q=ScheduledThresholdCm.coefficient a b) : Num input room (fun s => LatePrivateCutoffs.units q s.N) := by
  subst q
  exact (ScheduledThresholdCm.fast argN (.const a) (.const b) Input.live (fun _ => positive) (fun _ => bound)).eq
    fun s => ScheduledThresholdCm.cutoff_eq s.N a b positive

private theorem ordinaryInverse : Num input room (fun s => LatePrivateCutoffs.units (B s-1/100000) s.N) := by
  let a := fun s : Input => 100000*s.a-s.b
  let b := fun s : Input => 100000*s.b
  have A := ((Num.const 100000).mul argA).sub argB
  have D := (Num.const 100000).mul argB
  have positive (s : Input) : 0<b s := Nat.mul_pos (by decide) s.den
  have bound (s : Input) : a s≤3*b s := by unfold a b; have := s.baseLe; omega
  apply (ScheduledThresholdCm.fast argN A D Input.live positive bound).eq
  intro s
  change ScheduledThresholdCm.cutoff s.N (a s) (b s) = _
  rw [ScheduledThresholdCm.cutoff_eq _ _ _ (positive s)]
  by_cases enough : s.b≤100000*s.a
  · congr 1
    dsimp only [ScheduledThresholdCm.coefficient,B,a,b]
    rw [Nat.cast_sub enough]
    push_cast
    have d : (s.b : ℚ)≠0 := Nat.cast_ne_zero.mpr s.den.ne'
    field_simp
  · have no : a s=0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge enough)
    rw [ScheduledThresholdCm.coefficient,no,Nat.cast_zero,zero_div,LatePrivateCutoffs.units,LatePrivateCutoffs.units]
    simp only [zero_mul,zero_div,Nat.ceil_zero]
    congr 1
    apply Eq.symm
    apply Nat.ceil_eq_zero.mpr
    have bad : B s-1/100000≤0 := by
      unfold B ScheduledThresholdCm.coefficient
      have bp : (0:ℚ)<s.b := Nat.cast_pos.mpr s.den
      have x : (100000:ℚ)*s.a ≤ s.b := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge enough))
      rw [sub_nonpos,div_le_iff₀ bp]
      linarith only [x]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg bad (Nat.cast_nonneg _)) (by norm_num)

private theorem rawFast : Fast input room (fun s => levelTree (plan s.N (B s)) s.j) := by
  have ex := indexFast
  have cut := (nextFast id Fast.input Input.j _ argJ ex (fun _ => rfl)).eq
    (fun s => MainLevelTapeNumbersCm.next_eq s s.j)
  have upper := rootIndex
  have cap : Small room (fun s => MainLevelTapeNumbersCm.cap s.N) :=
    argN.width.add ((Small.const 100).mul (timeFast.small.add (.const 1)))
  have height := (ScheduledThresholdCm.height_fast argN (.const 409) (.const 500)).eq
    (fun s => RetimedMainNumeralsCm.height_eq s.live)
  have wid := ((((Bounded.const 5001).mul ex).add ((Bounded.const 5099).mul floorFast)).add
    (.const 9999)).div (.const 10000)
  have hi : Fast input room (fun s => T.bit (BitPrivateNumberSchedule.high s.N (MainRetimedCutRecurrenceCm.level s.N (B s) s.j))) := by
    simpa only [flag_eq] using notBit (ex.num.le_test thresholdFast)
  have rawHi := inverses (3341/10000) 3341 10000 (by decide) (by decide) (by norm_num [ScheduledThresholdCm.coefficient])
  have algHi := inverses (3335/10000) 3335 10000 (by decide) (by decide) (by norm_num [ScheduledThresholdCm.coefficient])
  have rawInv := ex.num.branch thresholdFast ordinaryInverse rawHi
  have algInv := ex.num.branch thresholdFast ordinaryInverse algHi
  have two := (Num.const 2).pow argN.size argN.width
  have repeats : Num input room (fun s => FifthPrintedRawQuota.repeats s.N) :=
    (((Num.const 64).mul two).mul (argN.size.add (.const 1))).size
  have candidates := (Num.const 128).mul repeats
  have raw := ((Num.const 4096).mul (candidates.add repeats)).mul rawInv
  have alg := ((Num.const 4096).mul algInv).mul repeats
  have frame : BitYNumber.FrameData input room (fun s => ((plan s.N (B s)).level s.j).frame) := by
    refine ⟨height,wid.power.eq (fun s => ?_),rationalFast,?_,upper,⟨cut,cap.mono (fun s => MainLevelTapeNumbersCm.level_bound s (s.j+1))⟩,
      hi,argN.size.add (.const 1),raw.eq (fun s => ?_),alg.eq (fun s => ?_),?_⟩
    · rw [MainRetimedCutRecurrenceCm.floor_eq]
      rfl
    · change Bounded input room (fun s => Wave3GPrivateTenMainInputs.base s.N (B s))
      simpa only [MainRetimedCutRecurrenceCm.floor_eq] using floorFast
    · change FifthPrintedStoppedSource.rawFromInverse
        (if MainRetimedCutRecurrenceCm.level s.N (B s) s.j ≤ NativeLateMainSchedule.threshold s.N then
          LatePrivateCutoffs.units (B s-1/100000) s.N else LatePrivateCutoffs.units (3341/10000) s.N) s.N = _
      unfold Plan.level plan MainTenQuotaNumeralsCm.numbered MainTenQuotaNumeralsCm.ordinary MainTenQuotaNumeralsCm.fast
      dsimp only
      rw [flag_eq]
      split <;> simp [*]
    · change algebraicCap s.N
        (if MainRetimedCutRecurrenceCm.level s.N (B s) s.j ≤ NativeLateMainSchedule.threshold s.N then
          LatePrivateCutoffs.units (B s-1/100000) s.N else LatePrivateCutoffs.units (3335/10000) s.N) = _
      unfold Plan.level plan MainTenQuotaNumeralsCm.numbered MainTenQuotaNumeralsCm.ordinary MainTenQuotaNumeralsCm.fast
      dsimp only
      rw [flag_eq]
      split <;> simp [*]
    · apply candidates.eq
      intro s
      change candidateCap s.N = _
      unfold Plan.level plan MainTenQuotaNumeralsCm.numbered MainTenQuotaNumeralsCm.ordinary MainTenQuotaNumeralsCm.fast
      dsimp only
      split <;> rfl
  exact ex.num.fast.pair (frame.fast.pair (Fast.const .nil))

def program : T := .pair (BitYSeed.body rawFast) .nil

def fee (s : Input) := (room s+2)^BitYSeed.exp rawFast

theorem computed (s : Input) :
    Call program (input s) (levelTree (plan s.N (B s)) s.j) (fee s) :=
  Call.body (BitYSeed.priced rawFast s _)

def selector (header : T) : T := .pair (.app (.literal program) (.mk .outer .arg)) header

theorem read_level (s : Input) : Call (selector (config s)) (num s.j) (levelTree (plan s.N (B s)) s.j) (fee s+10) := by
  apply Call.body
  exact ((computed s).run Within.literal (Within.outer.mk Within.arg)).mono (by omega)

def tableFee (s : Input) :=
  (s.N.size+s.a.size+s.b.size+(s.N.size.size+6).size+2)^BitYSeed.exp rawFast+10

theorem table (s : Input) : RetimedMainWalkCm.Table (plan s.N (B s)) (selector (config s))
    (tableFee s+MainLevelTapeNumbersCm.cap s.N) := by
  constructor
  · intro j top
    let updated : Input := {s with j := j, indexLe := by omega}
    have size := Nat.size_le_size (show j ≤ s.N.size.size+6 by omega)
    have cost : fee updated+10 ≤ tableFee s := by
      unfold fee tableFee room updated
      dsimp only
      exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) _
    exact ⟨_,(read_level updated).mono (cost.trans (Nat.le_add_right _ _)),level_repr _ _⟩
  · intro j _
    have seqBound := MainLevelTapeNumbersCm.level_bound s j
    have nextBound := MainLevelTapeNumbersCm.level_bound s (j+1)
    have floor := floor_bound s
    have baseFit : MainRetimedCutRecurrenceCm.base s.N (B s) ≤ MainLevelTapeNumbersCm.cap s.N := by
      unfold MainLevelTapeNumbersCm.cap
      omega
    refine ⟨seqBound.trans (Nat.le_add_left _ _),?_,nextBound.trans (Nat.le_add_left _ _)⟩
    exact (MainRetimedCutRecurrenceCm.floor_eq s.N (B s) ▸ baseFit).trans (Nat.le_add_left _ _)

end MainActualLevelTapeCm

#print axioms MainActualLevelTapeCm.read_level
#print axioms MainActualLevelTapeCm.table
