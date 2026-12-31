/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitYScreenTally
import all BitYScreenTally

@[expose] public section

/-! Count distinct prime labels in a supplied interval. The tape code
reuses Brown's verified duplicate test without selecting a printed band. -/
noncomputable section
namespace PrivateWindowCountCm

open BitXCode (T num leCode ltCode succCode)
open BitYCost (Call Within)
open BitYPrivate (factorsTree)
open BitYScreen (appears appears_run Narrow)

set_option autoImplicit false

def member (lower upper p : ℕ) : Bool := decide (lower < p ∧ p ≤ upper)

def tally (lower upper : ℕ) (fs : SmallPart.Factors) : ℕ :=
  ((fs.map Prod.fst).toFinset.filter (fun p => member lower upper p = true)).card

theorem tally_le (lower upper : ℕ) (fs : SmallPart.Factors) : tally lower upper fs ≤ fs.length := by
  refine (Finset.card_filter_le _ _).trans ?_
  simpa only [List.length_map] using (List.toFinset_card_le (l := fs.map Prod.fst))

private theorem tally_cons (lower upper : ℕ) (z : ℕ × ℕ) (zs : SmallPart.Factors) :
    tally lower upper (z :: zs) =
      if z.1 ∈ zs.map Prod.fst then tally lower upper zs
      else if member lower upper z.1 then tally lower upper zs + 1 else tally lower upper zs := by
  unfold tally
  rw [List.map_cons, List.toFinset_cons]
  by_cases found : z.1 ∈ zs.map Prod.fst
  · rw [ite_eq_left found, Finset.insert_eq_of_mem (List.mem_toFinset.mpr found)]
  · have absent : z.1 ∉ (zs.map Prod.fst).toFinset := by simpa using found
    rw [ite_eq_right found, Finset.filter_insert]
    split
    · exact Finset.card_insert_of_notMem (by simp [absent])
    · rfl

def test (lower upper p : T) : T :=
  .branch ((ltCode.app lower).app p) (.literal (.bit false)) ((leCode.app p).app upper)

theorem test_run {lower upper p ρ : T} {a b n i j k w : ℕ}
    (hl : Within lower ρ (num a) i) (hu : Within upper ρ (num b) j)
    (hp : Within p ρ (num n) k) (fit : n.size ≤ w) :
    Within (test lower upper p) ρ (.bit (member a b n)) (i + j + 2 * k + 152 * w + 100) := by
  let lowerCheck := BitYPre.lt_apply hl hp
  let upperCheck := BitYPre.le_apply hp hu
  have first := min_le_right a.size n.size
  have second := min_le_left n.size b.size
  unfold test member
  by_cases yes : a < n
  · rw [decide_eq_true yes] at lowerCheck
    simp only [yes, true_and]
    exact (lowerCheck.yes upperCheck).mono (by omega)
  · rw [decide_eq_false yes] at lowerCheck
    simp only [yes, false_and, decide_false]
    exact (lowerCheck.no Within.literal).mono (by omega)

def tallyBody : T :=
  let recurse := T.self.app T.arg.snd
  let p := T.arg.fst.fst
  let already := (T.mk (.literal appears) p).app T.arg.snd
  let eligible := test T.outer.fst T.outer.snd p
  .branch .arg (.literal (num 0)) (.branch already
    (.branch eligible recurse (succCode.app recurse)) recurse)

def stepFee (w : ℕ) : ℕ := w * (76 * w + 150) + 167 * w + 450

theorem tally_run (lower upper w : ℕ) {fs : SmallPart.Factors}
    (len : fs.length ≤ w) (narrow : Narrow w fs) :
    Within tallyBody (.pair (factorsTree fs) (.pair tallyBody (.pair (num lower) (num upper))))
      (num (tally lower upper fs)) (fs.length * stepFee w + 10) := by
  induction fs with
  | nil =>
    rw [List.length_nil, zero_mul, show tally lower upper [] = 0 by simp [tally]]
    exact (Within.arg.no .literal).mono (by decide)
  | cons z zs ih =>
    rw [List.length_cons] at len
    let e := T.pair (factorsTree (z :: zs)) (.pair tallyBody (.pair (num lower) (num upper)))
    have a : Within T.arg e (factorsTree (z :: zs)) 2 := .arg
    have cfg : Within T.outer e (.pair (num lower) (num upper)) 3 := .outer
    have fit := narrow z List.mem_cons_self
    have child := ih (by omega) (fun r hr => narrow r (List.mem_cons_of_mem _ hr))
    have tail := Within.app (Within.self (x := factorsTree (z :: zs))) a.right child
    have found := Within.app (.mk .literal a.left.left) a.right (appears_run zs fit)
    have eligible := test_run cfg.left cfg.right a.left.left fit
    have cost := Nat.mul_le_mul_right (76 * w + 150) (show zs.length ≤ w by omega)
    have bound := (BitYPre.size_self (tally lower upper zs)).trans (tally_le lower upper zs)
    rw [List.length_cons, Nat.succ_mul, tally_cons]
    by_cases yes : z.1 ∈ zs.map Prod.fst
    · rw [ite_eq_left yes]
      rw [decide_eq_true yes] at found
      exact (a.yes (found.yes tail)).mono (by unfold stepFee; omega)
    rw [ite_eq_right yes]
    rw [decide_eq_false yes] at found
    cases valid : member lower upper z.1 with
    | false =>
      rw [valid] at eligible
      exact (a.yes (found.no (eligible.no tail))).mono (by unfold stepFee; omega)
    | true =>
      rw [valid] at eligible
      exact (a.yes (found.no (eligible.yes (BitYPre.succ_apply tail)))).mono (by unfold stepFee; omega)

def guard (lo hi quota factors : T) : T :=
  (leCode.app quota).app ((T.mk (.literal tallyBody) (lo.mk hi)).app factors)

theorem guard_run {ρ lo hi quota factors : T} {a b q i j k t w : ℕ} {fs : SmallPart.Factors}
    (lo' : Within lo ρ (num a) i) (hi' : Within hi ρ (num b) j)
    (q' : Within quota ρ (num q) k) (fs' : Within factors ρ (factorsTree fs) t)
    (len : fs.length ≤ w) (narrow : Narrow w fs) :
    Within (guard lo hi quota factors) ρ (.bit (decide (q ≤ tally a b fs)))
      (i + j + k + t + w * stepFee w + 76 * w + 100) := by
  have sum := Within.app (.mk .literal (lo'.mk hi')) fs' (tally_run a b w len narrow)
  have guard := BitYPre.le_apply q' sum
  have size := (BitYPre.size_self (tally a b fs)).trans ((tally_le a b fs).trans len)
  have cost := Nat.mul_le_mul_right (stepFee w) len
  have compared := min_le_right q.size (tally a b fs).size
  exact guard.mono (by omega)

end PrivateWindowCountCm

#print axioms PrivateWindowCountCm.guard_run
