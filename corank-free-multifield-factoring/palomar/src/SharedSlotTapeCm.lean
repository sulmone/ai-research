module

public import FreshAddressTapeCm
public import SharedRootPoolCodeCm

public section

/-! A uniform online reader for one coefficient slot. The rational
address, Brown width and numeric base closure are read from tape. -/
noncomputable section
namespace SharedSlotTapeCm

open BitTape BitXCode BitYCost
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (InitR OutcomeR Strong allBits baseForm base_bound charge finalize headValue)
open SharedRootDrawCm (noise slotBits slotReader slotRun)
open BitTape.ScanReader (state waiting)

@[expose] def header (N n Q r : ℕ) (u : T) :=
  T.pair (BitYGaussian.settings (noise N) N.size)
    (.pair (num (n + 2)) (.pair (num N) (.pair (num n) (.pair u (headValue Q r)))))

private def drawBody : T :=
  let h := T.arg.fst
  .app (.mk (.literal BitYGaussian.vector) h.fst) (.mk h.snd.fst T.arg.snd)

private def finishBody : T :=
  let h := T.outer.fst.fst.snd.snd
  let finish := BitYSetup.Field.finish BitYSetup.Field.Guard.program
  let value := T.app (.app (.app (.app (.app (.app finish h.fst) h.snd.fst)
    (.literal .nil)) h.snd.snd.fst) h.snd.snd.snd) T.arg.fst.fst
  .branch .arg (.literal .nil) (.mk value (.literal .nil))

def body : T := .app (.lam finishBody) drawBody
def program : T := .pair body .nil

@[expose] def visit (N n Q r A D K : ℕ) :=
  BitYGaussian.vectorFee (noise N) N.size (n + 2) +
    charge N n Q r A D K (allBits N n Q r (noise N)) + 100

abbrev reader (N n Q r : ℕ) [NeZero N] := slotReader (N := N) (baseForm N n) Q r

private theorem checked_call (N n Q r A D K : ℕ) [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (w : List Bool) :
    ∃ out, Call program (.pair (header N n Q r u) (.bits w)) out (visit N n Q r A D K) ∧
      match (reader N n Q r).read w with
      | none => out = .nil
      | some a => ∃ y, out = .pair y .nil ∧ OutcomeR N (Strong n) a.1 y := by
  let ρ := TreeIO.frame body (.pair (header N n Q r u) (.bits w)) .nil
  have a : Within .arg ρ (.pair (header N n Q r u) (.bits w)) 2 := Within.arg
  have setup := (Within.literal (y := BitYGaussian.vector)).mk a.left.left
  have input := a.left.right.left.mk a.right
  have tick := Within.app setup input (BitYGaussian.vector_count (noise N) N.size (n + 2) w)
  change Within drawBody ρ _ _ at tick
  rw [SharedRootDrawCm.slot_read]
  unfold slotRun
  cases drawn : RoughDyadicCoefficientCursor.run (noise N) N.size (n + 2) w with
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
      (Nat.le_add_right _ (FiniteGaussianCost.radius (noise N) N.size).size)
    have radius : (FiniteGaussianCost.radius (noise N) N.size).size ≤ allBits N n Q r (noise N) :=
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
def ReplyFits (N n Q r A D K : ℕ) (u : T) (W : ℕ) : Prop :=
  ∀ w : List Bool, w.length ≤ slotBits N n → ∀ y,
    Call program (.pair (header N n Q r u) (.bits w)) y (visit N n Q r A D K) →
    TreeIO.width y ≤ W

theorem ready (N n Q r A D K W : ℕ) [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (width : ReplyFits N n Q r A D K u W) :
    Private.Observe.Ready (reader N n Q r) program (header N n Q r u) (visit N n Q r A D K)
      (slotBits N n) W (fun a out => ∃ y, out = .pair y .nil ∧ OutcomeR N (Strong n) a y ∧ TreeIO.width out ≤ W) := by
  intro w bounded
  obtain ⟨out, compiled, observed⟩ := checked_call N n Q r A D K init left right calls w
  refine ⟨out, compiled, width w bounded out compiled, ?_⟩
  cases result : (reader N n Q r).read w with
  | none => simpa only [result] using observed
  | some a =>
    rw [result] at observed
    obtain ⟨y, rfl, record⟩ := observed
    exact ⟨nofun, y, rfl, record, width w bounded _ compiled⟩

def block := Private.Observe.process program

def price (N n Q r A D K W : ℕ) (u : T) :=
  Private.Observe.work program (TreeIO.width (header N n Q r u)) (visit N n Q r A D K)
    (slotBits N n) W

theorem slot_exec {N n Q r A D K W : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (width : ReplyFits N n Q r A D K u W) {bits tail : List Bool} {a : Outcome N (Accepted n)}
    (hit : slotRun (baseForm N n) Q r bits = some (a, tail)) :
    ∃ used y, bits = used ++ tail ∧ used.length ≤ slotBits N n ∧ OutcomeR N (Strong n) a y ∧
      TreeIO.width (.pair y .nil) ≤ W ∧
      block.Exec (waiting (header N n Q r u) []) (state used (.pair y .nil) false) used
        (price N n Q r A D K W u) := by
  obtain ⟨used, exactWord, read, _⟩ := Observe.trace ((SharedRootDrawCm.slot_read _ _ _ _).trans hit)
  obtain ⟨coefficients, draws, _⟩ := SharedRootDrawCm.slot_reached hit
  obtain ⟨⟨head, split, stop⟩, _, _⟩ := BitYGaussian.vector_out draws
  have same := List.append_cancel_right (exactWord.symm.trans split)
  subst head
  obtain ⟨out, ⟨y, eq, record, size⟩, run⟩ := Private.Observe.run
    (ready N n Q r A D K W init left right calls width) read stop
  exact ⟨used, y, exactWord, stop, record, eq ▸ size, eq ▸ run⟩

end SharedSlotTapeCm

#print axioms SharedSlotTapeCm.slot_exec
