/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SharedRootDrawCm
public import BitYPreScan
public import BitTapeTreeCubic
import all BitYPreScan
import all BitTapeTreeCubic

@[expose] public section

noncomputable section
namespace SharedRootPoolCodeCm

open BitXCode (T RL num integer predCode)
open BitYCost (Within Call)
open BitYSetup.Field (InitR OutcomeR Strong allBits baseForm base_bound charge finalize headValue)
open BitYSetup.Field.Guard (tree)
open SharedRootDrawCm (noise poolRun result slotRun slot_reached)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open SharedRootDrawCm.FieldCode (body price)

def coefficientCall (N n : ℕ) (input : T) : T :=
  .app (.literal (.pair BitYGaussian.vector (BitYGaussian.settings (noise N) N.size)))
    (.mk (.literal (num (n + 2))) input)

def slotCall (N n Q r : ℕ) (u input : T) : T :=
  .app (.lam (body N n Q r u)) (coefficientCall N n input)

private theorem slot_counted {N n Q r A D K h : ℕ} [NeZero N]
    {rho u m v input : T} {bits tail : List Bool} {x : Outcome N (Accepted n)}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ j, Call v (num j.val) (integer (baseForm N n Q r j)) K)
    (get : Within input rho (.bits bits) h)
    (hit : slotRun (baseForm N n) Q r bits = some (x, tail)) :
    ∃ y, Within (slotCall N n Q r u input) rho (.pair (.pair y (.bits tail)) .nil)
        (price N n Q r A D K + h + 4) ∧ OutcomeR N (Strong n) x y := by
  obtain ⟨xs, gauss, checked⟩ := slot_reached hit
  let sigma := noise N
  let B := allBits N n Q r sigma
  let data := BitYGaussian.output (some (xs, tail))
  let frame := T.pair data (.pair (body N n Q r u) rho)
  have raw := BitYGaussian.vector_count sigma N.size (n + 2) bits
  rw [gauss] at raw
  have draw : Within (coefficientCall N n input) rho data
      (BitYGaussian.vectorFee sigma N.size (n + 2) + h + 4) :=
    (Within.app Within.literal (Within.mk Within.literal get) raw).mono (by omega)
  have coeff : Within (.fst (.fst .arg)) frame (tree xs) 4 := Within.arg.left.left
  have suffix : Within (.snd (.fst .arg)) frame (.bits tail) 4 := Within.arg.left.right
  have fits (j) : (baseForm N n Q r j).natAbs.size ≤ B :=
    (base_bound N n Q r j).trans (Nat.le_add_right _ _)
  have radius : (FiniteGaussianCost.radius sigma N.size).size ≤ B := Nat.le_add_left _ _
  obtain ⟨out, call, related⟩ := finalize (N := N) (n := n) (Q := Q) (r := r) (ρ := frame)
    Within.literal Within.literal Within.literal Within.literal Within.literal coeff
    init left right calls fits gauss radius
  have done : Within (body N n Q r u) frame (.pair (.pair out (.bits tail)) .nil)
      (19 + charge N n Q r A D K B) :=
    (Within.yes Within.arg ((call.mk suffix).mk Within.literal)).mono (by omega)
  refine ⟨out, (Within.app Within.lam draw done).mono ?_, ?_⟩
  · dsimp only [price, B, sigma]
    omega
  · rw [checked, result, ← BitNumericalFieldSetup.finish_eq]
    exact related

def prepend : T :=
  .branch .arg (.literal .nil)
    (.mk (.mk (.mk (.fst (.fst (.fst .outer))) (.fst (.fst .arg)))
        (.snd (.fst .arg))) (.literal .nil))

def advance : T :=
  .branch .arg (.literal .nil)
    (.app (.lam prepend)
      (.app (.snd .outer)
        (.mk (.app predCode (.fst (.fst .outer))) (.snd (.fst .arg)))))

def loop (N n Q r : ℕ) (u : T) : T :=
  .branch (.fst .arg) (.mk (.mk (.literal .nil) (.snd .arg)) (.literal .nil))
    (.app (.lam advance) (slotCall N n Q r u (.snd .arg)))

def frame (N n Q r : ℕ) (u : T) (s : ℕ) (bits : List Bool) : T :=
  .pair (.pair (num s) (.bits bits)) (.pair (loop N n Q r u) .nil)

def round (N n Q r A D K cap : ℕ) : ℕ :=
  price N n Q r A D K + 15 * cap.size + 80

/-- One tree loop runs all reached coefficient draws. Each next
invocation takes the preceding reply's unread suffix. All guard
results are stored in draw order. -/
theorem counted {N n Q r A D K s cap : ℕ} [NeZero N]
    {u m v : T} {bits tail : List Bool} {xs : List (Outcome N (Accepted n))}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ j, Call v (num j.val) (integer (baseForm N n Q r j)) K)
    (limit : s ≤ cap)
    (hit : poolRun (baseForm N n) Q r s bits = some (xs, tail)) :
    ∃ rows, Within (loop N n Q r u) (frame N n Q r u s bits)
        (.pair (.pair rows (.bits tail)) .nil) (s * round N n Q r A D K cap + 15) ∧
      RL (OutcomeR N (Strong n)) xs rows := by
  induction s generalizing bits xs with
  | zero =>
    cases hit
    let rho := frame N n Q r u 0 tail
    have idx : Within (.fst .arg) rho (num 0) 3 := Within.arg.left
    have take : Within (.snd .arg) rho (.bits tail) 3 := Within.arg.right
    rw [BitXCode.num_zero] at idx
    refine ⟨.nil, ?_, rfl⟩
    apply (Within.no idx ((Within.literal.mk take).mk Within.literal)).mono
    simp
  | succ s ih =>
    unfold poolRun at hit
    cases start : slotRun (N := N) (baseForm N n) Q r bits with
    | none => simp [start] at hit
    | some reply =>
      obtain ⟨x, rest⟩ := reply
      cases later : poolRun (N := N) (baseForm N n) Q r s rest with
      | none => simp [start, later] at hit
      | some reply =>
        obtain ⟨ys, last⟩ := reply
        simp only [start, Option.bind_some, later, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hit
        obtain ⟨rfl, rfl⟩ := hit
        let rho := frame N n Q r u (s + 1) bits
        have idx : Within (.fst .arg) rho (num (s + 1)) 3 := Within.arg.left
        have take : Within (.snd .arg) rho (.bits bits) 3 := Within.arg.right
        obtain ⟨y, first, head⟩ := slot_counted init left right calls take start
        obtain ⟨rows, remaining, written⟩ := ih (by omega) later
        let reply := T.pair (.pair y (.bits rest)) .nil
        let z := T.pair reply (.pair advance rho)
        have cursor : Within (.snd (.fst .arg)) z (.bits rest) 4 := Within.arg.left.right
        have counter : Within (.fst (.fst .outer)) z (num (s + 1)) 5 := Within.outer.left.left
        have dec := BitYPre.pred_visit counter
        rw [Nat.add_sub_cancel] at dec
        have self : Within (.snd .outer) z (.pair (loop N n Q r u) .nil) 4 := Within.outer.right
        have next := Within.app self (dec.mk cursor) remaining
        let done := T.pair (.pair rows (.bits last)) .nil
        let w := T.pair done (.pair prepend z)
        have readHead : Within (.fst (.fst (.fst .outer))) w y 6 := Within.outer.left.left.left
        have readRest : Within (.fst (.fst .arg)) w rows 4 := Within.arg.left.left
        have unread : Within (.snd (.fst .arg)) w (.bits last) 4 := Within.arg.left.right
        have put : Within prepend w (.pair (.pair (.pair y rows) (.bits last)) .nil) 22 := by
          apply (Within.yes Within.arg (((readHead.mk readRest).mk unread).mk Within.literal)).mono
          omega
        have resume := Within.app Within.lam next put
        have advanceRun : Within advance z (.pair (.pair (.pair y rows) (.bits last)) .nil) _ :=
          Within.yes Within.arg resume
        have full : Within (loop N n Q r u) rho (.pair (.pair (.pair y rows) (.bits last)) .nil) _ :=
          Within.positive idx (Nat.succ_pos _) (Within.app Within.lam first advanceRun)
        have width := Nat.size_le_size limit
        refine ⟨.pair y rows, full.mono ?_, ⟨y, rows, rfl, head, written⟩⟩
        simp only [Nat.add_mul, Nat.one_mul, round]
        omega

open BitTape in
def producer (N n Q r : ℕ) (u : T) : T :=
  .pair (.mk (.app (.literal (.pair (loop N n Q r u) .nil)) .arg) (.literal (.bit false))) .nil

open BitTape in
/-- Serialize the counted loop to Brown's physical tape evaluator.
Its input holds the remaining draw count and preloaded fair bits. -/
theorem physical {N n Q r A D K s cap : ℕ} [NeZero N]
    {u m v : T} {bits tail : List Bool} {xs : List (Outcome N (Accepted n))}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ j, Call v (num j.val) (integer (baseForm N n Q r j)) K)
    (limit : s ≤ cap)
    (hit : poolRun (baseForm N n) Q r s bits = some (xs, tail)) :
    ∃ rows, RL (OutcomeR N (Strong n)) xs rows ∧
      let input := T.pair (num s) (.bits bits)
      let out := T.pair (.pair rows (.bits tail)) .nil
      let work := s * round N n Q r A D K cap + 21
      (TreeIO.body (producer N n Q r u)).Exec (TreeIO.state input true) (TreeIO.state out false)
        (TreeIO.cubic (producer N n Q r u) (TreeIO.visits input out work)) := by
  obtain ⟨rows, run, related⟩ := counted init left right calls limit hit
  let input := T.pair (num s) (.bits bits)
  let out := T.pair (.pair rows (.bits tail)) .nil
  let work := s * round N n Q r A D K cap + 21
  let p := producer N n Q r u
  have call : Call p input (.pair out (.bit false)) work := by
    apply Call.body
    apply ((Within.app Within.literal Within.arg run).mk Within.literal).mono
    dsimp only [work]
    omega
  exact ⟨rows, related, (TreeIO.one call).mono (TreeIO.cubic_bound p input out false work _
    le_rfl)⟩

end SharedRootPoolCodeCm

#print axioms SharedRootPoolCodeCm.counted
#print axioms SharedRootPoolCodeCm.physical
