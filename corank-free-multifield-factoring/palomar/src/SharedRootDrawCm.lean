/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitYSetupWidths
public import Link1SubpoolClosure
public import OriginalFiniteCoefficientLaw
public import RetimedOpeningCm
import all BitYSetupWidths
import all OriginalFiniteCoefficientLaw

@[expose] public section

/-! Brown's coefficient cursor on one fixed rational environment.
Each slot keeps its own guard result. The product law describes the raw
coefficient draws before these guards and before any probe selection. -/
noncomputable section
namespace SharedRootDrawCm

open FairStoppedSuffix FairStoppedSuffix.Reader FiniteExpectation
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted finish)
open Link1SubpoolClosure (Pool independent)
open scoped Classical

abbrev Coefficients := List (Option ℤ)

abbrev noise := AuxiliaryPrintedScales.noise

theorem noise_pos (N : ℕ) : 0 < noise N := by
  unfold noise AuxiliaryPrintedScales.noise
  exact Nat.pow_pos (by decide)

def coefficientLaw (N n : ℕ) (positive : 0 < N.size) : Law Coefficients :=
  OriginalFiniteCoefficientLaw.vectors (noise N) N.size (noise_pos N) positive (n + 2)

variable {N n : ℕ} [NeZero N]

def result (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r : ℕ)
    (xs : Coefficients) : Outcome N (Accepted n) :=
  finish base (.row (Q, r)) xs

def slotReader (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r : ℕ) :
    Reader (Outcome N (Accepted n)) :=
  (RoughDyadicCoefficientCursor.vectorReader (noise N) N.size (n + 2)).bind fun xs =>
    .done (result base Q r xs)

def slotRun (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r : ℕ)
    (bits : List Bool) : Option (Outcome N (Accepted n) × List Bool) :=
  (RoughDyadicCoefficientCursor.run (noise N) N.size (n + 2) bits).map fun (xs, tail) =>
    (result base Q r xs, tail)

theorem slot_read (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r : ℕ) (bits : List Bool) :
    (slotReader (N := N) base Q r).read bits = slotRun base Q r bits := by
  rw [slotReader, execute_bind, RoughDyadicCoefficientCursor.read_eq, slotRun]
  cases RoughDyadicCoefficientCursor.run (noise N) N.size (n + 2) bits with
  | none => rfl
  | some pair => cases pair; rfl

theorem slot_mean (positive : 0 < N.size)
    (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r : ℕ)
    (pay : Outcome N (Accepted n) → ℝ) :
    (slotReader base Q r).mean pay =
      (coefficientLaw N n positive).mean (fun xs => pay (result base Q r xs)) := by
  rw [slotReader, mean_bind, coefficientLaw, OriginalFiniteCoefficientLaw.original]
  exact RoughDyadicCoefficientCursor.mean_eq _ _ _ (noise_pos N) _

def poolReader (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r : ℕ) :
    ℕ → Reader (List (Outcome N (Accepted n)))
  | 0 => .done []
  | s + 1 => (slotReader base Q r).bind fun out =>
      (poolReader base Q r s).bind fun rest => .done (out :: rest)

def poolRun (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r : ℕ) :
    ℕ → List Bool → Option (List (Outcome N (Accepted n)) × List Bool)
  | 0, bits => some ([], bits)
  | s + 1, bits => (slotRun base Q r bits).bind fun (out, rest) =>
      (poolRun base Q r s rest).map fun (outs, tail) => (out :: outs, tail)

theorem pool_read (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r s : ℕ)
    (bits : List Bool) : (poolReader (N := N) base Q r s).read bits = poolRun base Q r s bits := by
  induction s generalizing bits with
  | zero => rfl
  | succ s ih =>
    rw [poolReader, execute_bind, slot_read, poolRun]
    cases slotRun (N := N) base Q r bits with
    | none => rfl
    | some pair =>
      obtain ⟨out, rest⟩ := pair
      simp only [execute_bind, ih, Option.bind_some]
      cases poolRun (N := N) base Q r s rest with
      | none => rfl
      | some pair => cases pair; rfl

def evaluated (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r : ℕ) :
    (s : ℕ) → Pool Coefficients s → List (Outcome N (Accepted n))
  | 0, _ => []
  | s + 1, draws => result base Q r draws.1 :: evaluated base Q r s draws.2

/-- The actual ordered fair-bit reader tests exactly one product of
Brown's finite auxiliary-width coefficient law on the fixed environment. -/
theorem pool_mean (positive : 0 < N.size)
    (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r s : ℕ)
    (pay : List (Outcome N (Accepted n)) → ℝ) :
    (poolReader base Q r s).mean pay =
      (independent (coefficientLaw N n positive) s).mean
        (fun draws => pay (evaluated base Q r s draws)) := by
  induction s generalizing pay with
  | zero =>
    change pay [] = (independent (coefficientLaw N n positive) 0).mean (fun _ => pay [])
    rw [Law.mean_const]
  | succ s ih =>
    rw [poolReader, mean_bind, slot_mean positive]
    change _ = (OriginalFieldLaw.joint (coefficientLaw N n positive)
      (fun _ => independent (coefficientLaw N n positive) s)).mean
        (fun draws : OriginalFieldLaw.Tape Coefficients (Pool Coefficients s) =>
          pay (result base Q r draws.1 :: evaluated base Q r s draws.2))
    rw [OriginalFieldLaw.jointMean]
    apply congrArg (coefficientLaw N n positive).mean
    funext xs
    simp only [mean_bind, Reader.mean]
    exact ih (fun rest => pay (result base Q r xs :: rest))

private theorem all_bad_evaluated
    (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r : ℕ)
    (bad : Outcome N (Accepted n) → Prop) :
    ∀ (s : ℕ) (draws : Pool Coefficients s),
      (∀ out ∈ evaluated base Q r s draws, bad out) ↔
        Link1SubpoolClosure.allBad (fun xs => bad (result base Q r xs)) s draws
  | 0, _ => by simp [evaluated, Link1SubpoolClosure.allBad]
  | s + 1, draws => by
      simp only [evaluated, List.forall_mem_cons, Link1SubpoolClosure.allBad]
      exact and_congr_right (fun _ => all_bad_evaluated base Q r bad s draws.2)

/-- An individual guard rejection can be counted as one bad draw.
The event also admits tests on accepted field packets. -/
theorem all_bad_probability (positive : 0 < N.size)
    (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r s : ℕ)
    (bad : Outcome N (Accepted n) → Prop) :
    (poolReader base Q r s).mean (fun outs => if ∀ out ∈ outs, bad out then 1 else 0) =
      ((coefficientLaw N n positive).prob (fun xs => bad (result base Q r xs))) ^ s := by
  classical
  rw [pool_mean positive, ← Link1SubpoolClosure.all_bad_probability]
  unfold Law.prob
  apply Law.congr
  intro draws _
  rw [if_congr (all_bad_evaluated base Q r bad s draws) rfl rfl]

def slotBits (N n : ℕ) : ℕ := (n + 2) * (N.size ^ 24 * BitYGaussian.cap (noise N) N.size)

theorem slot_reached {base : ℕ → ℕ → FieldIncidences.Form (n + 2)} {Q r : ℕ}
    {out : Outcome N (Accepted n)} {bits tail : List Bool}
    (hit : slotRun base Q r bits = some (out, tail)) :
    ∃ xs, RoughDyadicCoefficientCursor.run (noise N) N.size (n + 2) bits = some (xs, tail) ∧
      out = result base Q r xs := by
  unfold slotRun at hit
  cases lookup : RoughDyadicCoefficientCursor.run (noise N) N.size (n + 2) bits with
  | none => simp [lookup] at hit
  | some pair =>
    obtain ⟨xs, rest⟩ := pair
    rw [lookup, Option.map_some] at hit
    cases hit
    exact ⟨xs, rfl, rfl⟩

theorem pool_consumed {base : ℕ → ℕ → FieldIncidences.Form (n + 2)} {Q r s : ℕ}
    {outs : List (Outcome N (Accepted n))} {bits tail : List Bool}
    (hit : poolRun base Q r s bits = some (outs, tail)) :
    BitYGaussian.Used bits tail (s * slotBits N n) ∧ outs.length = s := by
  induction s generalizing bits outs with
  | zero =>
    cases hit
    exact ⟨by simpa only [Nat.zero_mul] using BitYGaussian.Used.zero tail, rfl⟩
  | succ s ih =>
    unfold poolRun at hit
    cases first : slotRun (N := N) base Q r bits with
    | none => simp [first] at hit
    | some pair =>
      obtain ⟨out, rest⟩ := pair
      cases later : poolRun (N := N) base Q r s rest with
      | none => simp [first, later] at hit
      | some pair =>
        obtain ⟨more, last⟩ := pair
        simp only [first, Option.bind_some, later, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hit
        obtain ⟨rfl, rfl⟩ := hit
        obtain ⟨xs, take, _⟩ := slot_reached first
        have h := (BitYGaussian.vector_out take).1
        obtain ⟨read, len⟩ := ih later
        refine ⟨?_, by simp [len]⟩
        rw [Nat.succ_mul, Nat.add_comm]
        exact h.add read

theorem slot_row {base : ℕ → ℕ → FieldIncidences.Form (n + 2)} {Q r : ℕ}
    {a : Accepted n} {bits tail : List Bool}
    (hit : slotRun (N := N) base Q r bits = some (.row a, tail)) :
    a.Q = Q ∧ a.r = r ∧
      PhysicalFieldSetup.ValidField (N := N) Q r (base Q r) a.coefficients a.field := by
  obtain ⟨xs, _, row⟩ := slot_reached hit
  unfold result finish at row
  cases actual : PhysicalFieldSetup.run (N := N) Q r (base Q r) xs with
  | failed => simp [actual] at row
  | factor j proper => simp [actual] at row
  | row F =>
    have same : a = ⟨Q, r, xs, F⟩ := Outcome.row.inj (N := N) (by simpa [actual] using row)
    subst a
    exact ⟨rfl, rfl, PhysicalFieldSetup.returned _ _ _ _ _ actual⟩

theorem pool_rows {base : ℕ → ℕ → FieldIncidences.Form (n + 2)} {Q r s : ℕ}
    {outs : List (Outcome N (Accepted n))} {bits tail : List Bool}
    (hit : poolRun base Q r s bits = some (outs, tail)) :
    ∀ a, Outcome.row a ∈ outs → a.Q = Q ∧ a.r = r ∧
      PhysicalFieldSetup.ValidField (N := N) Q r (base Q r) a.coefficients a.field := by
  induction s generalizing bits outs with
  | zero => cases hit; simp
  | succ s ih =>
    unfold poolRun at hit
    cases first : slotRun (N := N) base Q r bits with
    | none => simp [first] at hit
    | some pair =>
      obtain ⟨out, rest⟩ := pair
      cases later : poolRun (N := N) base Q r s rest with
      | none => simp [first, later] at hit
      | some pair =>
        obtain ⟨more, last⟩ := pair
        simp only [first, Option.bind_some, later, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hit
        obtain ⟨rfl, rfl⟩ := hit
        intro a present
        rcases List.mem_cons.mp present with h | h
        · subst out
          exact slot_row first
        · exact ih later a h

private theorem consumed_prefix {α : Type} (reader : Reader α)
    {bits tail : List Bool} {out : α} (seen : reader.read bits = some (out, tail)) :
    ∃ used, bits = used ++ tail ∧ reader.read used = some (out, []) := by
  induction reader generalizing bits with
  | done a =>
    cases seen
    exact ⟨[], rfl, rfl⟩
  | draw left right ihLeft ihRight =>
    cases bits with
    | nil => cases seen
    | cons bit bits =>
      cases bit with
      | false =>
        obtain ⟨used, eq, exact⟩ := ihLeft seen
        exact ⟨false :: used, congrArg (List.cons false) eq, exact⟩
      | true =>
        obtain ⟨used, eq, exact⟩ := ihRight seen
        exact ⟨true :: used, congrArg (List.cons true) eq, exact⟩

theorem pool_prefix {base : ℕ → ℕ → FieldIncidences.Form (n + 2)} {Q r s : ℕ}
    {outs : List (Outcome N (Accepted n))} {bits tail : List Bool}
    (hit : poolRun base Q r s bits = some (outs, tail)) :
    ∃ used, bits = used ++ tail ∧ used.length ≤ s * slotBits N n ∧
      poolRun base Q r s used = some (outs, []) := by
  obtain ⟨⟨u, splitU, bounded⟩, _⟩ := pool_consumed hit
  obtain ⟨v, splitV, replay⟩ := consumed_prefix (poolReader base Q r s)
    ((pool_read base Q r s bits).trans hit)
  have same := List.append_cancel_right (splitU.symm.trans splitV)
  subst v
  exact ⟨u, splitU, bounded, (pool_read base Q r s u).symm.trans replay⟩

open BitTape.PreHit in
/-- Start on the returned main opening's anchor and consume a new
chronological suffix. The opening still runs at its own main width. -/
theorem after_opening {k s : ℕ} {base : ℕ → ℕ → FieldIncidences.Form (n + 2)}
    (ready : BitPublicAttempt.Ready k N) {p : BitTape.Opening.record k N}
    {outs : List (Outcome N (Accepted n))} {bits rest tail : List Bool}
    (opening : Main.setup ready bits = some (.row p, rest))
    (pool : poolRun base p.1.Q p.1.r s rest = some (outs, tail)) :
    ∃ u v, bits = (u ++ v) ++ tail ∧
      u.length ≤ BitTape.Opening.limit k N ∧ v.length ≤ s * slotBits N n ∧
      Main.setup ready u = some (.row p, []) ∧
      poolRun base p.1.Q p.1.r s v = some (outs, []) := by
  obtain ⟨u, splitU, boundedU, replayU, _⟩ := RetimedOpeningCm.setup_run ready opening
  obtain ⟨v, splitV, boundedV, replayV⟩ := pool_prefix pool
  exact ⟨u, v, by rw [splitU, splitV, List.append_assoc], boundedU, boundedV, replayU, replayV⟩

open Polynomial

/-- The supplied centered form evaluates to N at the reached rational
anchor. Every accepted field has that same modular root and degree. -/
theorem pool_shared_root [Nontrivial (ZMod N)]
    {base : ℕ → ℕ → FieldIncidences.Form (n + 2)} {Q r s : ℕ}
    (anchor : FieldIncidences.evaluation (base Q r) (r, Q) = (N : ℤ))
    {outs : List (Outcome N (Accepted n))} {bits tail : List Bool}
    (hit : poolRun base Q r s bits = some (outs, tail)) :
    ∀ a, Outcome.row a ∈ outs →
      a.Q = Q ∧ a.r = r ∧
      (PhysicalPublicPolynomial.polynomial a.field).natDegree = n + 2 ∧
      aeval (PublicAnchorGuards.point N r Q) (PhysicalPublicPolynomial.polynomial a.field) = 0 := by
  intro a present
  obtain ⟨hq, hr, field⟩ := pool_rows hit a present
  have leading : a.field (Fin.last (n + 2)) ≠ 0 := by
    intro zero
    exact field.leadUnit.ne_zero (by rw [zero, Int.cast_zero])
  have eval : FieldIncidences.evaluation a.field (r, Q) = (N : ℤ) := by
    rw [field.coefficients]
    unfold MainParentChildIncidences.tapeForm
    rw [FifthIncoming.sampledAnchor _ _ (by simp [VectorCoefficientLaw.listed]), anchor]
  exact ⟨hq, hr, PhysicalPublicPolynomial.degree _ leading,
    PhysicalPublicPolynomial.guardedRoot _ leading eval field.qUnit⟩

namespace FieldCode

open BitXCode (T num integer)
open BitYCost (Within Call)
open BitYSetup.Field (InitR OutcomeR Strong allBits baseForm base_bound charge finalize headValue)
open BitYSetup.Field.Guard (program tree)
open BitYGaussian (output vctx vector vector_count vectorFee)

def finishCode (N n Q r : ℕ) (u : T) : T :=
  let f := BitYSetup.Field.finish program
  let args := T.app (.app (.app (.app (.app f (.literal (num N))) (.literal (num n)))
    (.literal .nil)) (.literal u)) (.literal (headValue Q r))
  .app args (.fst (.fst .arg))

def body (N n Q r : ℕ) (u : T) : T :=
  .branch .arg (.literal .nil)
    (.mk (.mk (finishCode N n Q r u) (.snd (.fst .arg))) (.literal .nil))

def code (N n Q r : ℕ) (u : T) : T := .app (.lam (body N n Q r u)) vector

def price (N n Q r A D K : ℕ) : ℕ :=
  vectorFee (noise N) N.size (n + 2) +
    charge N n Q r A D K (allBits N n Q r (noise N)) + 21

def OutputR (out : Option (Outcome N (Accepted n) × List Bool)) (p : T) : Prop :=
  match out with
  | none => p = .nil
  | some (x, tail) =>
      ∃ y, p = .pair (.pair y (.bits tail)) .nil ∧ OutcomeR N (Strong n) x y

/-- The counted tree evaluator composes Brown's coefficient program
with its actual field finalizer. The resident base closure and its
three callback prices are the inputs to this fragment. -/
theorem counted {Q r A D K : ℕ} {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ j, Call v (num j.val) (integer (baseForm N n Q r j)) K)
    (bits : List Bool) :
    ∃ y, Within (code N n Q r u) (vctx (noise N) N.size (n + 2) bits) y (price N n Q r A D K) ∧
      OutputR (slotRun (N := N) (baseForm N n) Q r bits) y := by
  let sigma := noise N
  let rho := vctx sigma N.size (n + 2) bits
  have draws := vector_count sigma N.size (n + 2) bits
  unfold slotRun
  cases sampled : RoughDyadicCoefficientCursor.run sigma N.size (n + 2) bits with
  | none =>
    change Within vector rho (output (RoughDyadicCoefficientCursor.run sigma N.size (n + 2) bits)) _
      at draws
    rw [sampled] at draws
    refine ⟨.nil, ?_, ?_⟩
    · apply (Within.app Within.lam draws (Within.no Within.arg Within.literal)).mono
      dsimp only [price, sigma]
      omega
    · rfl
  | some pair =>
    obtain ⟨xs, tail⟩ := pair
    let frame := T.pair (output (some (xs, tail))) (.pair (body N n Q r u) rho)
    let B := allBits N n Q r sigma
    have coeff : Within (.fst (.fst .arg)) frame (tree xs) 4 := Within.arg.left.left
    have suffix : Within (.snd (.fst .arg)) frame (.bits tail) 4 := Within.arg.left.right
    have fits (j) : (baseForm N n Q r j).natAbs.size ≤ B :=
      (base_bound N n Q r j).trans (Nat.le_add_right _ _)
    have radius : (FiniteGaussianCost.radius sigma N.size).size ≤ B := Nat.le_add_left _ _
    obtain ⟨out, checked, related⟩ := finalize
      (N := N) (n := n) (Q := Q) (r := r) (ρ := frame)
      Within.literal Within.literal Within.literal Within.literal Within.literal coeff
      init left right calls fits sampled radius
    have marked : Within (body N n Q r u) frame (.pair (.pair out (.bits tail)) .nil)
        (19 + charge N n Q r A D K B) := by
      apply (Within.yes Within.arg ((checked.mk suffix).mk Within.literal)).mono
      omega
    change Within vector rho (output (RoughDyadicCoefficientCursor.run sigma N.size (n + 2) bits)) _
      at draws
    rw [sampled] at draws
    refine ⟨.pair (.pair out (.bits tail)) .nil, ?_, ?_⟩
    · apply (Within.app Within.lam draws marked).mono
      unfold price
      dsimp only [B, sigma]
      omega
    · refine ⟨out, rfl, ?_⟩
      unfold result
      rwa [← BitNumericalFieldSetup.finish_eq]

end FieldCode

end SharedRootDrawCm

#print axioms SharedRootDrawCm.pool_mean
#print axioms SharedRootDrawCm.all_bad_probability
#print axioms SharedRootDrawCm.after_opening
#print axioms SharedRootDrawCm.pool_shared_root
#print axioms SharedRootDrawCm.FieldCode.counted
