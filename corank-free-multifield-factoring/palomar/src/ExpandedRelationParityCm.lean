/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedPrivateSurveyCm

public section

/-! Compute sparse flags from the actual expanded relation. Its
retained-column codes are already positive. Code zero is reserved
for the private row bit. -/
noncomputable section
namespace ExpandedRelationParityCm

open BitTape BitXCode BitYCost
open BitYPrivate (listTree)
open SparseParityRuns (Entry flags)

set_option maxRecDepth 27000
set_option maxHeartbeats 3900000

structure Row where
  original : T
  retained : Bool
  terms : List (Entry ℕ)
  positive : ∀ e ∈ terms, 0 < e.1

@[expose] def input (r : Row) := T.pair (.bit r.retained) (.pair r.original (BitYFlag.pack id r.terms))

@[expose] def keys (r : Row) := flags id r.terms

@[expose] def codes (r : Row) := if r.retained then 0 :: keys r else keys r

private theorem flag_pos (r : Row) {k : ℕ} (included : k ∈ keys r) : 0 < k := by
  rw [keys, SparseParityRuns.mem_flags _ Function.injective_id] at included
  by_contra off
  have missing (e : Entry ℕ) (seen : e ∈ r.terms) : id e.1 ≠ id k :=
    fun equal => off (by
      have same : e.1 = k := equal
      simpa only [same] using r.positive e seen)
  have zero : SparseParityRuns.weight id k r.terms = 0 := by
    unfold SparseParityRuns.weight
    have all : r.terms.map (fun e => if id e.1 = id k then e.2 else 0) = r.terms.map (fun _ => 0) :=
      List.map_congr_left fun e seen => ite_eq_right (missing e seen)
    rw [all]
    simp
  exact included zero

theorem sorted (r : Row) : (codes r).Pairwise (· < ·) := by
  have ordered : (keys r).Pairwise (· < ·) := BitYFlag.sorted id r.terms
  cases flag : r.retained
  · simpa only [codes, flag, Bool.false_eq_true, ite_false] using ordered
  · simp only [codes, flag, ite_true, List.pairwise_cons]
    exact ⟨fun _ seen => flag_pos r seen, ordered⟩

theorem marker (r : Row) : 0 ∈ codes r ↔ r.retained = true := by
  have absent : 0 ∉ keys r := fun found => (Nat.lt_irrefl _ (flag_pos r found))
  cases flag : r.retained <;> simp [codes, flag, absent]

theorem marker_shape (r : Row) :
    codes r = PrivateParityColumnCm.tags r.retained ((keys r).map Nat.pred) := by
  have recover : ((keys r).map Nat.pred).map Nat.succ = keys r := by
    rw [List.map_map]
    calc
      _ = (keys r).map id := List.map_congr_left (fun k present => Nat.succ_pred_eq_of_pos (flag_pos r present))
      _ = _ := by simp
  cases bit : r.retained <;> simp [codes, PrivateParityColumnCm.tags, bit, recover]


private theorem tree_eq (keys : List ℕ) : BitYSparseMount.data id keys = listTree num keys := by
  induction keys with
  | nil => rfl
  | cons k tail ih =>
    change T.pair (num k) (BitYSparseMount.data id tail) = T.pair (num k) (listTree num tail)
    rw [ih]

private def base : T := .app (.lam BitYFlag.reduceBody) T.arg.snd.snd

private def body : T := .branch T.arg.fst base (.mk (.literal (num 0)) base)

def program : T := .pair body .nil

@[expose] def price (r : Row) (limit : ℕ) := BitYFlag.reduceCost r.terms.length limit + 25

theorem counted (r : Row) (limit : ℕ) (fit : ∀ e ∈ r.terms, e.1.size ≤ limit) :
    Call program (input r) (listTree num (codes r)) (price r limit) := by
  apply Call.body
  let env := TreeIO.frame body (input r) .nil
  have arg : Within .arg env (input r) 2 := Within.arg
  have reduced := BitYFlag.reduce_run id Function.injective_id r.terms fit env
  rw [tree_eq] at reduced
  have raw := Within.app Within.lam arg.right.right reduced
  cases flag : r.retained with
  | false =>
    have f := arg.left
    rw [flag] at f
    simp only [codes, flag, Bool.false_eq_true, ite_false]
    exact (f.no raw).mono (by unfold price; omega)
  | true =>
    have f := arg.left
    rw [flag] at f
    simp only [codes, flag, ite_true]
    exact (f.yes (Within.literal.mk raw)).mono (by unfold price; omega)

end ExpandedRelationParityCm

#print axioms ExpandedRelationParityCm.counted
#print axioms ExpandedRelationParityCm.marker
