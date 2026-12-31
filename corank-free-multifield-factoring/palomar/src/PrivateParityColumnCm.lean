module

public import BitYPrePrimitives
public import BitTapeTreeStep
import all BitYPrePrimitives
import all BitTapeTreeStep

public section

/-! Coordinate zero records the private-row indicator. Shift each
existing column by one to preserve ordering and reserve coordinate zero. -/
noncomputable section
namespace PrivateParityColumnCm

open BitTape BitXCode BitYCost
open scoped BigOperators

@[expose] def tags (retained : Bool) (xs : List ℕ) : List ℕ :=
  if retained then 0 :: xs.map Nat.succ else xs.map Nat.succ

theorem sorted (retained : Bool) {xs : List ℕ} (ordered : xs.Pairwise (· < ·)) :
    (tags retained xs).Pairwise (· < ·) := by
  have shifted : (xs.map Nat.succ).Pairwise (· < ·) :=
    List.pairwise_map.mpr (ordered.imp (fun h => Nat.succ_lt_succ h))
  cases retained
  · exact shifted
  · apply List.pairwise_cons.mpr
    exact ⟨fun _ y => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp y; exact Nat.succ_pos x, shifted⟩

theorem private_entry (retained : Bool) (xs : List ℕ) :
    0 ∈ tags retained xs ↔ retained = true := by
  cases retained <;> simp [tags]

theorem existing_entry (retained : Bool) (xs : List ℕ) (p : ℕ) :
    p + 1 ∈ tags retained xs ↔ p ∈ xs := by
  cases retained <;> simp [tags, Nat.succ_eq_add_one]

theorem selected_even {I : Type} [DecidableEq I] (selection : Finset I) (retained : I → Bool)
    (kernel : (∑ i ∈ selection, if retained i then (1 : ZMod 2) else 0) = 0) :
    Even (selection.filter (fun i => retained i = true)).card := by
  have num : ((selection.filter (fun i => retained i = true)).card : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simpa only [Nat.cast_one] using kernel
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp num)

@[expose] def row (xs : List ℕ) := xs.foldr (fun n tail => T.pair (num n) tail) .nil

@[expose] def fee : List ℕ → ℕ
  | [] => 8
  | x :: tail => 15 * x.size + 35 + fee tail

private def mapBody : T :=
  .branch .arg (.literal .nil)
    (.mk (.app succCode T.arg.fst) (.app .self T.arg.snd))

private theorem map_run (xs : List ℕ) (ρ : T) :
    Within mapBody (TreeIO.frame mapBody (row xs) ρ) (row (xs.map Nat.succ)) (fee xs) := by
  induction xs with
  | nil => exact (Within.arg.no Within.literal).mono (by decide)
  | cons x xs ih =>
    let ctx := TreeIO.frame mapBody (row (x :: xs)) ρ
    have root : Within .arg ctx (.pair (num x) (row xs)) 2 := Within.arg
    have add := BitYPre.succ_apply root.left
    have rest := Within.app Within.self root.right ih
    exact (root.yes (add.mk rest)).mono (by simp only [fee]; omega)

private def body : T :=
  let shifted := T.app (.literal (.pair mapBody .nil)) T.arg.snd
  .branch T.arg.fst shifted (.mk (.literal (num 0)) shifted)

def program : T := .pair (.mk body (.literal (.bit true))) .nil
def block := TreeIO.body program

theorem counted (retained : Bool) (xs : List ℕ) :
    Call program (.pair (.bit retained) (row xs)) (.pair (row (tags retained xs)) (.bit true))
      (fee xs + 20) := by
  apply Call.body
  let ctx := TreeIO.frame (.mk body (.literal (.bit true))) (.pair (.bit retained) (row xs)) .nil
  have root : Within .arg ctx (.pair (.bit retained) (row xs)) 2 := Within.arg
  have shifted := Within.app Within.literal root.right (map_run xs .nil)
  cases retained
  · exact (((root.left.no shifted).mk Within.literal).mono (by omega))
  · exact (((root.left.yes (Within.literal.mk shifted)).mk Within.literal).mono (by omega))

theorem run (retained : Bool) (xs : List ℕ) :
    block.Exec (TreeIO.state (.pair (.bit retained) (row xs)) true) (TreeIO.state (row (tags retained xs)) true)
      (TreeIO.bill program (.pair (.bit retained) (row xs)) (row (tags retained xs)) true (fee xs + 20)) :=
  TreeIO.one (counted retained xs)

end PrivateParityColumnCm

#print axioms PrivateParityColumnCm.selected_even
#print axioms PrivateParityColumnCm.run
