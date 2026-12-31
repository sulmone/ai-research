/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpandedSignedSplitCm
public import BitYPrePrimitives
import all BitYPrePrimitives

public section

/-! Read the actual stamped field in every post-peel atom. Keep only
the requested field, with original row identity and signed exponents. -/
noncomputable section
namespace SignedFieldRowSelectCm

open BitTape BitXCode BitYCost
open BitYPrivate (listTree)
open PhysicalSignedPeelingCm (Row StampedAtom atomTree)
open ExpandedSignedSplitCm (SignedAtom atomPart signedAtomTree)

set_option maxHeartbeats 1100000
set_option maxRecDepth 29000

@[expose] def matching (k : ℕ) (es : List SignedAtom) := es.filter (fun e => e.1.field == k)

@[expose] def fieldAtoms (k : ℕ) (r : Row StampedAtom) := matching k (atomPart r.entries)

@[expose] def input (k : ℕ) (r : Row StampedAtom) := T.pair (num k) (r.tree atomTree)
@[expose] def output (k : ℕ) (r : Row StampedAtom) :=
  T.pair r.identity (listTree signedAtomTree (fieldAtoms k r))

private def test : T := .app (.app eqCode T.arg.fst.fst.fst) .outer
private def next : T := .app .self T.arg.snd
private def filterBody : T :=
  .branch .arg (.literal .nil) (.branch test next (T.arg.fst.mk next))

@[expose] def filterFee (k : ℕ) (es : List SignedAtom) := (76*k.size+145)*es.length+4

private theorem filtered (k : ℕ) (es : List SignedAtom) :
    Within filterBody (TreeIO.frame filterBody (listTree signedAtomTree es) (num k))
      (listTree signedAtomTree (matching k es)) (filterFee k es) := by
  induction es with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp [filterFee])
  | cons e es ih =>
    let env := TreeIO.frame filterBody (listTree signedAtomTree (e::es)) (num k)
    have a : Within T.arg env (T.pair (signedAtomTree e) (listTree signedAtomTree es)) 2 := Within.arg
    have actual : Within T.arg.fst.fst.fst env (num e.1.field) 5 := a.left.left.left
    have key : Within T.outer env (num k) 3 := Within.outer
    have same := BitYPre.eq_apply actual key
    have tail := Within.app Within.self a.right ih
    have low : min e.1.field.size k.size ≤ k.size := min_le_right _ _
    by_cases h : e.1.field = k
    · rw [decide_eq_true h] at same
      have out := Within.yes (a := .literal .nil) a
        (Within.yes (a := next) same (a.left.mk tail))
      have bounded : Within _ env _ (filterFee k (e::es)) := out.mono (by
        unfold filterFee
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
        omega)
      simpa only [filterBody, test, next, env, matching, List.filter_cons, beq_iff_eq, h, decide_true, ite_true, listTree, List.foldr_cons]
        using bounded
    · rw [decide_eq_false h] at same
      have out := Within.yes (a := .literal .nil) a
        (Within.no (b := T.arg.fst.mk next) same tail)
      have bounded : Within _ env _ (filterFee k (e::es)) := out.mono (by
        unfold filterFee
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
        omega)
      simpa only [filterBody, test, next, env, matching, List.filter_cons, beq_iff_eq, h, decide_false, ite_false]
        using bounded

private def write : T := T.arg.snd.fst.fst.mk
  (.app (.mk (.literal filterBody) T.arg.fst) T.arg.snd.fst.snd.snd)

private def body : T :=
  (T.app (.lam write) (T.arg.fst.mk (.app (.literal ExpandedSignedSplitCm.program) T.arg.snd))).mk
    (.literal (.bit true))

def program : T := .pair body .nil
def block := TreeIO.body program

@[expose] def steps (k : ℕ) (r : Row StampedAtom) :=
  ExpandedSignedSplitCm.fee r.entries + filterFee k (atomPart r.entries) + 60

theorem counted (k : ℕ) (r : Row StampedAtom) :
    Call program (input k r) (.pair (output k r) (.bit true)) (steps k r) := by
  apply Call.body
  let env := TreeIO.frame body (input k r) .nil
  have a : Within T.arg env (input k r) 2 := Within.arg
  have split := (ExpandedSignedSplitCm.counted r).run Within.literal a.right
  let mid := T.pair (num k) (.pair (ExpandedSignedSplitCm.output r) (.bit true))
  let rho := TreeIO.frame write mid env
  have v : Within T.arg rho mid 2 := Within.arg
  have field : Within T.arg.fst rho (num k) 3 := v.left
  have es : Within T.arg.snd.fst.snd.snd rho (listTree signedAtomTree (atomPart r.entries)) 6 :=
    v.right.left.right.right
  have select := Within.app (Within.literal.mk field) es (filtered k (atomPart r.entries))
  have written : Within write rho (output k r) _ := v.right.left.left.mk select
  have result := (Within.app Within.lam (a.left.mk split) written).mk
    (Within.literal (y := .bit true))
  exact result.mono (by unfold steps; omega)

def price (k : ℕ) (r : Row StampedAtom) := TreeIO.bill program (input k r) (output k r) true (steps k r)

theorem physical (k : ℕ) (r : Row StampedAtom) :
    block.Exec (TreeIO.state (input k r) true) (TreeIO.state (output k r) true) (price k r) :=
  TreeIO.one (counted k r)

end SignedFieldRowSelectCm

#print axioms SignedFieldRowSelectCm.physical
