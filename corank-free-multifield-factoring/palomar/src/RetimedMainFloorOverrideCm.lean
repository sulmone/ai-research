module

public import RetimedMainCallbackCm
public import BitSeedSelection
public import BitTapePrivateSourceEngine
import all BitSeedSelection
import all BitTapePrivateSourceEngine

public section

/-! Replace the actual last Main frame's search and rational widths
independently. The algebraic report and recursive stop use the same base. -/
noncomputable section
namespace RetimedMainFloorOverrideCm

open BitTape BitXCode BitYCost
open BitYSource.Rank (Request)
open BitTape.Private.Entry (Setting)
open BitTape.Private.Entry.Setting (controller)
open BitTape.Private.Source (Dispatched dispatchTree childRequest Ticket Work Done bill)
open BitTape.TreeIO (state width)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open SmallFactorStreamedTrials (ret)
open RetimedMainCallbackCm (Plan)
open LateInternalGatePrices (genus)
open BitSeedSelection.IntegerSchedule (degree degree_exact)
open private ceilCast from BitSeedSelection

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2800000

abbrev delta : ℝ := TenScreenSchedule.delta_10

@[expose] def numericBits (N : ℕ) (scale : ℚ) : ℕ :=
  ⌈scale * ((degree 409 500 N * N.size.size : ℕ) : ℚ) / (409/500)⌉₊

theorem bits_eq {N : ℕ} (pos : 0 < N) (scale : ℚ) :
    numericBits N scale = AuxiliaryPrintedScales.bits delta (scale:ℝ) N := by
  have degree : degree 409 500 N = ActualFieldDegree.degree delta N := by
    simpa only [delta, TenScreenSchedule.delta_10, Nat.cast_ofNat] using
      (degree_exact 409 500 N (by decide) (by decide) pos)
  unfold numericBits AuxiliaryPrintedScales.bits AuxiliaryPrintedScales.time
  rw [←ceilCast, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, degree]
  norm_num [delta, TenScreenSchedule.delta_10]

@[expose] def search (N : ℕ) (B : ℚ) : ℕ := 2 ^ numericBits N (B+1/100)
@[expose] def rational (N : ℕ) : ℕ := 2 ^ numericBits N 1000

theorem search_eq {N : ℕ} (pos : 0 < N) (B : ℚ) :
    search N B = AuxiliaryPrintedScales.alphabet delta ((B:ℝ)+1/100) N := by
  unfold search AuxiliaryPrintedScales.alphabet
  rw [bits_eq pos, Rat.cast_add]
  norm_num

theorem rational_eq {N : ℕ} (pos : 0 < N) :
    rational N = AuxiliaryPrintedScales.alphabet delta 1000 N := by
  unfold rational AuxiliaryPrintedScales.alphabet
  rw [bits_eq pos]
  norm_num

variable {N k q : ℕ}

@[expose] def stop : BitYSource.Kids.Branch N := fun _ _ => ret .failed

@[expose] def widened (r : Request N) (V y : ℕ) : Request N :=
  {r with
    s := {r.s with V}
    params := {r.params with y, Y := r.params.base, child := stop}}

@[expose] def mountInput (ctx : T) (r : Request N) (V y : ℕ) : T :=
  .pair (BitTape.Trial.request ctx r) (.pair (num V) (num y))

private def mountBody : T :=
  let req := T.arg.fst
  let strip := req.snd.fst
  let params := req.snd.snd.snd
  let V := T.arg.snd.fst
  let y := T.arg.snd.snd
  let wide := strip.fst.mk (strip.snd.fst.mk (V.mk strip.snd.snd.snd))
  let rest := params.snd.snd.snd.snd
  let next := params.fst.mk (params.snd.fst.mk (y.mk (rest.fst.mk rest)))
  (req.fst.mk (wide.mk (req.snd.snd.fst.mk next))).mk (.literal (.bit true))

def mount : T := .pair mountBody .nil

theorem mount_call (ctx : T) (r : Request N) (V y : ℕ) :
    Call mount (mountInput ctx r V y)
      (.pair (BitTape.Trial.request ctx (widened r V y)) (.bit true)) 170 := by
  apply Call.body
  let ρ := TreeIO.frame mountBody (mountInput ctx r V y) .nil
  have x : Within .arg ρ (mountInput ctx r V y) 2 := .arg
  have req := x.left
  have strip := req.right.left
  have params := req.right.right.right
  have V := x.right.left
  have y := x.right.right
  have wide := strip.left.mk (strip.right.left.mk (V.mk strip.right.right.right))
  have rest := params.right.right.right.right
  have next := params.left.mk (params.right.left.mk (y.mk (rest.left.mk rest)))
  exact (((req.left.mk (wide.mk (req.right.right.left.mk next))).mk Within.literal)).mono (by decide)

theorem mounted_geometry {c : Plan N} {a : Setting k N} {h j : ℕ}
    (s : ZMod q) (pos : 0 < N) :
    let r := widened (c.later a q s h j) (search N c.floor) (rational N)
    r.s.q = q ∧ r.s.slope = s.val ∧ r.s.M = AuxiliaryPrintedScales.height delta N ∧
    r.s.V = AuxiliaryPrintedScales.alphabet delta ((c.floor:ℝ)+1/100) N ∧
    r.params.y = AuxiliaryPrintedScales.alphabet delta 1000 N ∧
    r.params.Y = LatePrivateCutoffs.units c.floor N ∧
    r.params.base = LatePrivateCutoffs.units c.floor N := by
  exact ⟨rfl,rfl,rfl,search_eq pos _,rational_eq pos,c.floor_eq,c.floor_eq⟩

theorem mount_run (ctx : T) (r : Request N) (V y : ℕ) :
    (TreeIO.body mount).Exec (state (mountInput ctx r V y) true)
      (state (BitTape.Trial.request ctx (widened r V y)) true)
      (TreeIO.bill mount (mountInput ctx r V y) (BitTape.Trial.request ctx (widened r V y)) true 170) :=
  TreeIO.one (mount_call ctx r V y)

theorem q_min {B : ℚ} (strict : (47/50:ℝ) < B) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ q,
      LatePrivateCutoffs.units B N < q →
      AuxiliaryPrintedScales.alphabet delta (47/50) N ≤ q := by
  have dp : 0 < delta := by norm_num [delta, TenScreenSchedule.delta_10]
  have bp : (0:ℝ) < B := (by norm_num : (0:ℝ) < 47/50).trans strict
  have scales := (AuxiliaryPrintedScales.alphabetScale delta (47/50) dp (by norm_num)).eventually_lt
    (LatePrivateCutoffs.units_limit bp) strict
  filter_upwards [scales, FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N trend time
  intro q above
  have low : 0 < AuxiliaryPrintedScales.alphabet delta (47/50) N := Nat.pow_pos (by decide)
  have hi : 0 < LatePrivateCutoffs.units B N := Nat.pow_pos (by decide)
  have loglt := (div_lt_div_iff_of_pos_right time).mp trend
  exact ((Nat.cast_lt.mp ((Real.log_lt_log_iff (Nat.cast_pos.mpr low) (Nat.cast_pos.mpr hi)).mp loglt)).trans above).le

end RetimedMainFloorOverrideCm

#print axioms RetimedMainFloorOverrideCm.mount_run
#print axioms RetimedMainFloorOverrideCm.mounted_geometry
#print axioms RetimedMainFloorOverrideCm.q_min
