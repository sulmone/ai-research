module

public import SharedSlotTapeCm
public import Wave3GPrivateTenMainInputs
public import Batteries.Tactic.OpenPrivate
import all SharedSlotTapeCm

@[expose] public section

/-! The fixed physically paid coefficient slot reads the real Main
width from its own serialized header. -/
noncomputable section
namespace RetimedMainNoiseSlotCm

open BitTape BitXCode BitYCost
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (InitR OutcomeR Strong allBits baseForm base_bound charge finalize headValue)
open BitTape.ScanReader (state waiting)
open FairStoppedSuffix FairStoppedSuffix.Reader
open SharedRootDrawCm (result)
open private drawBody finishBody from SharedSlotTapeCm

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

def header (σ N n Q r : ℕ) (u : T) :=
  T.pair (BitYGaussian.settings σ N.size)
    (.pair (num (n + 2)) (.pair (num N) (.pair (num n) (.pair u (headValue Q r)))))

abbrev body := SharedSlotTapeCm.body
abbrev program := SharedSlotTapeCm.program

def visit (σ N n Q r A D K : ℕ) :=
  BitYGaussian.vectorFee σ N.size (n + 2) + charge N n Q r A D K (allBits N n Q r σ) + 100

def slotBits (σ N n : ℕ) := (n + 2) * (N.size^24 * BitYGaussian.cap σ N.size)

def slotRun {N n : ℕ} [NeZero N] (σ : ℕ) (base : ℕ → ℕ → FieldIncidences.Form (n+2)) (Q r : ℕ)
    (bits : List Bool) : Option (Outcome N (Accepted n) × List Bool) :=
  (RoughDyadicCoefficientCursor.run σ N.size (n+2) bits).map (fun (xs,tail) => (result base Q r xs,tail))

def reader (σ N n Q r : ℕ) [NeZero N] : Reader (Outcome N (Accepted n)) :=
  (RoughDyadicCoefficientCursor.vectorReader σ N.size (n+2)).bind (fun xs => .done (result (baseForm N n) Q r xs))

theorem reader_read (σ N n Q r : ℕ) [NeZero N] (bits : List Bool) :
    (reader σ N n Q r).read bits = slotRun σ (baseForm N n) Q r bits := by
  rw [reader, execute_bind, RoughDyadicCoefficientCursor.read_eq, slotRun]
  cases RoughDyadicCoefficientCursor.run σ N.size (n+2) bits with
  | none => rfl
  | some x => cases x; rfl

theorem slot_reached {N n σ Q r : ℕ} [NeZero N] {base : ℕ → ℕ → FieldIncidences.Form (n+2)}
    {bits tail : List Bool} {o : Outcome N (Accepted n)}
    (hit : slotRun σ base Q r bits = some (o,tail)) :
    ∃ xs, RoughDyadicCoefficientCursor.run σ N.size (n+2) bits = some (xs,tail) ∧
      o = result base Q r xs := by
  unfold slotRun at hit
  cases seen : RoughDyadicCoefficientCursor.run σ N.size (n+2) bits with
  | none => simp [seen] at hit
  | some z =>
    obtain ⟨xs, rest⟩ := z
    rw [seen, Option.map_some] at hit
    cases hit
    exact ⟨xs, rfl, rfl⟩

theorem reader_mean (σ N n Q r : ℕ) [NeZero N] (sp : 0<σ) (np : 0<N.size)
    (pay : Outcome N (Accepted n) → ℝ) :
    (reader σ N n Q r).mean pay =
      (OriginalFiniteCoefficientLaw.vectors σ N.size sp np (n+2)).mean
        (fun xs => pay (result (baseForm N n) Q r xs)) := by
  rw [reader, mean_bind, OriginalFiniteCoefficientLaw.original]
  exact RoughDyadicCoefficientCursor.mean_eq _ _ _ sp _

private theorem checked_call (σ N n Q r A D K : ℕ) [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (w : List Bool) :
    ∃ out, Call program (.pair (header σ N n Q r u) (.bits w)) out (visit σ N n Q r A D K) ∧
      match (reader σ N n Q r).read w with
      | none => out = .nil
      | some a => ∃ y, out = .pair y .nil ∧ OutcomeR N (Strong n) a.1 y := by
  let ρ := TreeIO.frame body (.pair (header σ N n Q r u) (.bits w)) .nil
  have a : Within .arg ρ (.pair (header σ N n Q r u) (.bits w)) 2 := Within.arg
  have setup := (Within.literal (y := BitYGaussian.vector)).mk a.left.left
  have input := a.left.right.left.mk a.right
  have tick := Within.app setup input (BitYGaussian.vector_count σ N.size (n + 2) w)
  change Within drawBody ρ _ _ at tick
  rw [reader_read]
  unfold slotRun
  cases drawn : RoughDyadicCoefficientCursor.run σ N.size (n + 2) w with
  | none =>
    rw [drawn] at tick
    exact ⟨.nil, Call.body ((Within.app Within.lam tick (Within.arg.no Within.literal)).mono
      (by unfold visit; omega)), rfl⟩
  | some p =>
    obtain ⟨xs, tail⟩ := p
    rw [drawn] at tick
    let reply := BitYGaussian.output (some (xs, tail))
    let ρ' := TreeIO.frame finishBody reply ρ
    have env : Within .outer ρ' ρ 3 := Within.outer
    have h := env.left.left.right.right
    have decoded : Within T.arg.fst.fst ρ' (BitYSetup.Field.Guard.tree xs) 4 := Within.arg.left.left
    have baseFits (i) := (base_bound N n Q r i).trans
      (Nat.le_add_right _ (FiniteGaussianCost.radius σ N.size).size)
    have radius : (FiniteGaussianCost.radius σ N.size).size ≤ allBits N n Q r σ :=
      Nat.le_add_left _ _
    obtain ⟨y, finished, related⟩ := finalize h.left h.right.left Within.literal h.right.right.left
      h.right.right.right decoded init left right calls baseFits drawn radius
    have endRun : Within finishBody ρ' (.pair y .nil) _ :=
      Within.arg.yes (finished.mk Within.literal)
    refine ⟨.pair y .nil, Call.body ((Within.app Within.lam tick endRun).mono ?_), y, rfl, ?_⟩
    · unfold visit allBits
      omega
    · simpa only [SharedRootDrawCm.result, ← BitNumericalFieldSetup.finish_eq] using related

/-- Bound the reached serialized reply of this implementation. The
bound concerns actual evaluator outputs on the allowed prefixes. -/
def ReplyFits (σ N n Q r A D K : ℕ) (u : T) (W : ℕ) : Prop :=
  ∀ w : List Bool, w.length ≤ slotBits σ N n → ∀ y,
    Call program (.pair (header σ N n Q r u) (.bits w)) y (visit σ N n Q r A D K) →
    TreeIO.width y ≤ W

theorem ready (σ N n Q r A D K W : ℕ) [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (width : ReplyFits σ N n Q r A D K u W) :
    Private.Observe.Ready (reader σ N n Q r) program (header σ N n Q r u) (visit σ N n Q r A D K)
      (slotBits σ N n) W (fun a out => ∃ y, out = .pair y .nil ∧ OutcomeR N (Strong n) a y ∧ TreeIO.width out ≤ W) := by
  intro w bounded
  obtain ⟨out, compiled, observed⟩ := checked_call σ N n Q r A D K init left right calls w
  refine ⟨out, compiled, width w bounded out compiled, ?_⟩
  cases result : (reader σ N n Q r).read w with
  | none => simpa only [result] using observed
  | some a =>
    rw [result] at observed
    obtain ⟨y, rfl, record⟩ := observed
    exact ⟨nofun, y, rfl, record, width w bounded _ compiled⟩

def block := Private.Observe.process program

def price (σ N n Q r A D K W : ℕ) (u : T) :=
  Private.Observe.work program (TreeIO.width (header σ N n Q r u)) (visit σ N n Q r A D K)
    (slotBits σ N n) W

theorem slot_exec {σ N n Q r A D K W : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (width : ReplyFits σ N n Q r A D K u W) {bits tail : List Bool} {a : Outcome N (Accepted n)}
    (hit : slotRun σ (baseForm N n) Q r bits = some (a, tail)) :
    ∃ used y, bits = used ++ tail ∧ used.length ≤ slotBits σ N n ∧ OutcomeR N (Strong n) a y ∧
      TreeIO.width (.pair y .nil) ≤ W ∧
      block.Exec (waiting (header σ N n Q r u) []) (state used (.pair y .nil) false) used
        (price σ N n Q r A D K W u) := by
  obtain ⟨used, exactWord, read, _⟩ := Observe.trace ((reader_read σ N n Q r bits).trans hit)
  obtain ⟨coefficients, draws, _⟩ := slot_reached hit
  obtain ⟨⟨head, split, stop⟩, _, _⟩ := BitYGaussian.vector_out draws
  have same := List.append_cancel_right (exactWord.symm.trans split)
  subst head
  obtain ⟨out, ⟨y, eq, record, size⟩, run⟩ := Private.Observe.run
    (ready σ N n Q r A D K W init left right calls width) read stop
  exact ⟨used, y, exactWord, stop, record, eq ▸ size, eq ▸ run⟩

end RetimedMainNoiseSlotCm

#print axioms RetimedMainNoiseSlotCm.slot_exec
#print axioms RetimedMainNoiseSlotCm.reader_mean
