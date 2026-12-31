/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandLowerDependenciesCm
public import BitPrivateTopInput
public import BandArchiveIdealParityCm
import all BitPrivateTopInput

public section

/-! Build one natural source request and its bulk template. The
caller supplies numerical windows and a request prime. The selected
field supplies the common opening and its coefficient closure. -/
noncomputable section
namespace CompactSourceTemplateCm

open BitTape BitXCode BitYCost
open BitYFeasible (Num Fast Small)
open BitYSource.Rank (Request)
open BitYSource.Point (Params)

set_option maxHeartbeats 3000000
set_option maxRecDepth 28000

structure Window where
  prime : ℕ
  height : ℕ
  sourceSpan : ℕ
  bulkSpan : ℕ
  rational : ℕ
  lower : ℕ
  upper : ℕ
  base : ℕ
  fast : Bool

def Window.tree (w : Window) : T :=
  .pair (num w.prime) (.pair (num w.height) (.pair (num w.sourceSpan) (.pair (num w.bulkSpan)
    (.pair (num w.rational) (.pair (num w.lower) (.pair (num w.upper)
      (.pair (num w.base) (.bit w.fast))))))))

def Window.width (w : Window) : ℕ :=
  w.prime.size + w.height.size + w.sourceSpan.size + w.bulkSpan.size +
    w.rational.size + w.lower.size + w.upper.size + w.base.size

structure Field where
  window : Window
  N : ℕ
  n : ℕ
  Q : ℕ
  r : ℕ
  code : T

def input (a : Field) : T :=
  .pair a.window.tree (.pair (num a.N) (.pair (num a.n) (.pair (num a.Q) (.pair (num a.r) a.code))))

def room (a : Field) : ℕ := a.window.width + a.N.size + a.n.size + a.Q.size + a.r.size

@[expose] noncomputable def slope (a : Field) : ℕ :=
  RetainedColumnCodes.residue a.window.prime (BitPrivateTopInput.slope a.window.prime a.Q a.r)

noncomputable def strip (bulk : Bool) (a : Field) : BitPrivateBudgetedRank.Strip :=
  ⟨a.window.prime, a.window.height, if bulk then a.window.bulkSpan else a.window.sourceSpan,
    a.Q, a.r, slope a⟩

def params (bulk : Bool) (a : Field) : Params a.N :=
  ⟨a.window.prime, a.window.rational, if bulk then a.window.lower else a.window.upper,
    a.window.base, 0, a.window.fast, true, 0, (fun _ _ bits => some (.failed, bits)), .nil⟩

def context (a : Field) : T := .pair (num 0) a.code

@[expose] def entry : T := .pair T.arg.snd .nil

theorem entry_call (a : Field) : Call entry (context a) a.code 3 :=
  Call.body Within.arg.right

noncomputable def request (bulk : Bool) (a : Field) (F : FieldIncidences.Form (a.n + 2))
    (W K : ℕ) (coeff : ∀ j, Call a.code (num j.val) (integer (F j)) K)
    (lim : ∀ j, (F j).natAbs.size ≤ W) : Request a.N :=
  ⟨strip bulk a, a.n + 2, F, a.code, W, K, coeff, lim, params bulk a⟩

noncomputable def frame (bulk : Bool) (a : Field) : T :=
  .pair (context a) (.pair (BitYPublic.Floor.Strip.tree (strip bulk a))
    (.pair (num (a.n + 2)) (BitYSource.Point.params (params bulk a))))

theorem frame_eq (bulk : Bool) (a : Field) (F : FieldIncidences.Form (a.n + 2))
    (W K : ℕ) (coeff : ∀ j, Call a.code (num j.val) (integer (F j)) K)
    (lim : ∀ j, (F j).natAbs.size ≤ W) :
    frame bulk a = Trial.request (context a) (request bulk a F W K coeff lim) := by rfl

@[expose] def allowed (a : Field) : Prop := NativeLiteralPrimeTest.test a.window.prime = true ∧ a.Q.Coprime a.window.prime

@[expose] instance (a : Field) : Decidable (allowed a) := by unfold allowed; infer_instance

noncomputable def packet (a : Field) : T :=
  .pair (frame false a)
    (.pair (BandLowerDependenciesCm.bounds a.window.lower a.window.upper) (frame true a))

noncomputable def output (a : Field) : T :=
  if allowed a then .pair (packet a) (.bit true) else .pair .nil (.bit false)

private theorem src : Fast input room input := Fast.input

private theorem size_lt (a : Field) :
    a.N.size ≤ room a ∧ a.n.size ≤ room a ∧ a.Q.size ≤ room a ∧ a.r.size ≤ room a ∧
    a.window.prime.size ≤ room a ∧ a.window.height.size ≤ room a ∧
    a.window.sourceSpan.size ≤ room a ∧ a.window.bulkSpan.size ≤ room a ∧
    a.window.rational.size ≤ room a ∧ a.window.lower.size ≤ room a ∧
    a.window.upper.size ≤ room a ∧ a.window.base.size ≤ room a := by
  unfold room Window.width
  omega

private theorem NatN : Num input room Field.N := ⟨Small.scale.mono (fun a => (size_lt a).1), src.right.left⟩
private theorem Natn : Num input room Field.n := ⟨Small.scale.mono (fun a => (size_lt a).2.1), src.right.right.left⟩
private theorem NatQ : Num input room Field.Q := ⟨Small.scale.mono (fun a => (size_lt a).2.2.1), src.right.right.right.left⟩
private theorem Natr : Num input room Field.r := ⟨Small.scale.mono (fun a => (size_lt a).2.2.2.1), src.right.right.right.right.left⟩
private theorem Natp : Num input room (fun a => a.window.prime) := ⟨Small.scale.mono (fun a => (size_lt a).2.2.2.2.1), src.left.left⟩
private theorem NatM : Num input room (fun a => a.window.height) := ⟨Small.scale.mono (fun a => (size_lt a).2.2.2.2.2.1), src.left.right.left⟩
private theorem sourceSpan : Fast input room (fun a => num a.window.sourceSpan) := src.left.right.right.left
private theorem bulkSpan : Fast input room (fun a => num a.window.bulkSpan) := src.left.right.right.right.left
private theorem rational : Fast input room (fun a => num a.window.rational) := src.left.right.right.right.right.left
private theorem lower : Fast input room (fun a => num a.window.lower) := src.left.right.right.right.right.right.left
private theorem upper : Fast input room (fun a => num a.window.upper) := src.left.right.right.right.right.right.right.left
private theorem base : Fast input room (fun a => num a.window.base) := src.left.right.right.right.right.right.right.right.left
private theorem fast : Fast input room (fun a => .bit a.window.fast) := src.left.right.right.right.right.right.right.right.right
private theorem code : Fast input room Field.code := src.right.right.right.right.right

private theorem frameFast (bulk : Bool) : Fast input room (frame bulk) := by
  have root : Num input room slope := BitYFlag.slope Natr NatQ Natp
  have span : Fast input room (fun a => num (if bulk then a.window.bulkSpan else a.window.sourceSpan)) := by
    cases bulk
    · exact sourceSpan
    · exact bulkSpan
  have cutoff : Fast input room (fun a => num (if bulk then a.window.lower else a.window.upper)) := by
    cases bulk
    · exact upper
    · exact lower
  have stripRun := Natp.fast.pair (NatM.fast.pair (span.pair (NatQ.fast.pair (Natr.fast.pair root.fast))))
  have controls := NatN.fast.pair (Natp.fast.pair (rational.pair (cutoff.pair (base.pair
    ((Fast.const (num 0)).pair (fast.pair ((Fast.const (.bit true)).pair
      ((Fast.const (integer 0)).pair (Fast.const .nil)))))))))
  have ctx := (Fast.const (num 0)).pair code
  exact ctx.pair (stripRun.pair ((Natn.add (.const 2)).fast.pair controls))

private theorem primeFast : Fast input room (fun a => .bit (NativeLiteralPrimeTest.test a.window.prime)) := by
  obtain ⟨p, _, baseCost, evaluated⟩ := Natp.fast
  have small : Small room (fun a => BitYArithmetic.primePrice a.window.prime.size) :=
    ((Small.const (1000000 *
      (NativeLiteralPrimeTest.constant + NativeLiteralPrimeTest.constant.size + 1))).mul
        ((Natp.width.add (.const 1)).pow 8)).mono
          (fun a => BitYArithmetic.primePrice_bound a.window.prime.size)
  refine ⟨.app BitYArithmetic.primeCode p, _, baseCost.add small, ?_⟩
  intro a env
  obtain ⟨steps, fits, reached⟩ := evaluated a env
  exact Within.mono (BitYArithmetic.prime_counted reached)
    (Nat.add_le_add_right fits _)

private theorem outputFast : Fast input room output := by
  have packetRun := (frameFast false).pair ((lower.pair upper).pair (frameFast true))
  have active := packetRun.pair (Fast.const (.bit true))
  have idle : Fast input room (fun _ => .pair .nil (.bit false)) := Fast.const _
  have choose := BitYProbeCount.chooseBit primeFast
    (BitYProbeCount.chooseBit ((NatQ.gcd Natp).eq_test (.const 1)) active idle) idle
  apply choose.output_eq
  intro a
  cases h : NativeLiteralPrimeTest.test a.window.prime
  · simp [h, output, allowed]
  · by_cases c : a.Q.Coprime a.window.prime
    · simp [h, output, allowed, c, Nat.Coprime, packet, BandLowerDependenciesCm.bounds]
    · simp [h, output, allowed, c]

noncomputable def treeProgram : T := BitYSeed.body outputFast
noncomputable def visits (a : Field) := (room a + 2) ^ BitYSeed.exp outputFast
noncomputable def program : T := .pair treeProgram .nil
noncomputable def block := TreeIO.body program

theorem counted (a : Field) : Call program (input a) (output a) (visits a) :=
  Call.body (BitYSeed.priced outputFast a _)

theorem seeded (a : Field) (good : allowed a) :
    block.Exec (TreeIO.state (input a) true) (TreeIO.state (packet a) true)
      (TreeIO.bill program (input a) (packet a) true (visits a)) := by
  have paid := counted a
  rw [output, ite_eq_left good] at paid
  exact TreeIO.one paid

theorem rejected (a : Field) (bad : ¬allowed a) :
    block.Exec (TreeIO.state (input a) true) (TreeIO.state .nil false)
      (TreeIO.bill program (input a) .nil false (visits a)) := by
  have paid := counted a
  rw [output, ite_eq_right bad] at paid
  exact TreeIO.one paid

theorem packet_eq (a : Field) (F : FieldIncidences.Form (a.n + 2)) (W K : ℕ)
    (coeff : ∀ j, Call a.code (num j.val) (integer (F j)) K)
    (lim : ∀ j, (F j).natAbs.size ≤ W) :
    packet a =
      .pair (Trial.request (context a) (request false a F W K coeff lim))
        (.pair (BandLowerDependenciesCm.bounds a.window.lower a.window.upper)
          (Trial.request (context a) (request true a F W K coeff lim))) := by rfl

theorem trial_ok (bulk : Bool) (a : Field) (F : FieldIncidences.Form (a.n + 2)) (W K limit : ℕ)
    (coeff : ∀ j, Call a.code (num j.val) (integer (F j)) K)
    (lim : ∀ j, (F j).natAbs.size ≤ W) (lookup : 3 ≤ limit)
    (frameFits : TreeIO.width (frame bulk a) ≤ limit)
    (sized : (request bulk a F W K coeff lim).sized limit) :
    Trial.Ok entry (context a) (request bulk a F W K coeff lim) limit := by
  refine ⟨(entry_call a).mono lookup, frameFits, sized, ?_, ?_⟩
  · simp [request, params]
  · simp [request, params]

end CompactSourceTemplateCm

#print axioms CompactSourceTemplateCm.seeded
#print axioms CompactSourceTemplateCm.rejected
#print axioms CompactSourceTemplateCm.trial_ok
