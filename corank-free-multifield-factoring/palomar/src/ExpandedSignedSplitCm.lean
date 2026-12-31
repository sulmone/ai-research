module

public import PhysicalSignedPeelingCm

public section

/-! Split an actual expanded signed row into the existing rational
entry word and its exact stamped, signed field atoms. -/
noncomputable section
namespace ExpandedSignedSplitCm

open BitTape BitXCode BitYCost
open BitYPrivate (listTree)
open PhysicalSignedPeelingCm (Row StampedAtom atomTree)
open SignedPeelingSubstitutionCm (Entry)

set_option maxRecDepth 27000
set_option maxHeartbeats 650000

abbrev SignedAtom := StampedAtom × ℤ

@[expose] def rationalPart (es : List (Entry StampedAtom)) : List LiteralPublicRational.Entry :=
  es.filterMap fun e => match e.1 with
    | .inl k => some (k,e.2)
    | .inr _ => none

@[expose] def atomPart (es : List (Entry StampedAtom)) : List SignedAtom :=
  es.filterMap fun e => match e.1 with
    | .inl _ => none
    | .inr a => some (a,e.2)

@[expose] def signedAtomTree (e : SignedAtom) : T := .pair (atomTree e.1) (integer e.2)

@[expose] def rationalTree (es : List (Entry StampedAtom)) :=
  listTree BitYReconstruct.entryTree (rationalPart es)

@[expose] def atomsTree (es : List (Entry StampedAtom)) :=
  listTree signedAtomTree (atomPart es)

@[expose] def output (r : Row StampedAtom) :=
  T.pair r.identity (.pair (rationalTree r.entries) (atomsTree r.entries))

private def pushSplit : T :=
  let e := T.outer.fst.fst
  let kind := e.fst.fst
  let payload := e.fst.snd
  let rats := T.arg.fst
  let atoms := T.arg.snd
  let rational := payload.fst.mk (payload.snd.mk e.snd)
  let atom := payload.mk e.snd
  .branch kind ((rational.mk rats).mk atoms) (rats.mk (atom.mk atoms))

private def splitBody : T :=
  .branch .arg (.literal (.pair .nil .nil)) (.app (.lam pushSplit) (.app .self T.arg.snd))

@[expose] def fee (es : List (Entry StampedAtom)) := 70*es.length+8

private theorem split_counted (es : List (Entry StampedAtom)) (ctx : T) :
    Within splitBody (TreeIO.frame splitBody (PhysicalSignedPeelingCm.wordTree atomTree es) ctx)
      (.pair (rationalTree es) (atomsTree es)) (fee es) := by
  induction es with
  | nil => exact (Within.arg.no Within.literal).mono (by decide)
  | cons e es ih =>
    let env := TreeIO.frame splitBody (PhysicalSignedPeelingCm.wordTree atomTree (e::es)) ctx
    let tail := T.pair (rationalTree es) (atomsTree es)
    let here := TreeIO.frame pushSplit tail env
    have input : Within .arg env (.pair (PhysicalSignedPeelingCm.entryTree atomTree e)
      (PhysicalSignedPeelingCm.wordTree atomTree es)) 2 := Within.arg
    have recurse := Within.app Within.self input.right ih
    have old : Within T.outer.fst.fst here (PhysicalSignedPeelingCm.entryTree atomTree e) 5 :=
      Within.outer.left.left
    have rest : Within .arg here tail 2 := Within.arg
    rcases e with ⟨(k|a), n⟩
    · have kind : Within T.outer.fst.fst.fst.fst here .nil 7 := old.left.left
      have payload : Within T.outer.fst.fst.fst.snd here
          (.pair (num (LiteralPublicRational.code k)) (BitYReconstruct.keyTree k)) 7 := old.left.right
      have emitted : Within pushSplit here (.pair (rationalTree ((.inl k,n)::es)) (atomsTree ((.inl k,n)::es))) _ :=
        kind.no (((payload.left.mk (payload.right.mk old.right)).mk rest.left).mk rest.right)
      exact (input.yes (Within.app Within.lam recurse emitted)).mono (by simp only [fee,List.length_cons]; omega)
    · have kind : Within T.outer.fst.fst.fst.fst here (.bit true) 7 := old.left.left
      have payload : Within T.outer.fst.fst.fst.snd here (atomTree a) 7 := old.left.right
      have emitted : Within pushSplit here (.pair (rationalTree ((.inr a,n)::es)) (atomsTree ((.inr a,n)::es))) _ :=
        kind.yes (rest.left.mk ((payload.mk old.right).mk rest.right))
      exact (input.yes (Within.app Within.lam recurse emitted)).mono (by simp only [fee,List.length_cons]; omega)

private def body : T :=
  .mk (.mk T.arg.fst (.app (.lam splitBody) T.arg.snd)) (.literal (.bit true))

def program : T := .pair body .nil
def block := TreeIO.body program

def price (r : Row StampedAtom) :=
  TreeIO.bill program (r.tree atomTree) (output r) true (fee r.entries+12)

theorem counted (r : Row StampedAtom) :
    Call program (r.tree atomTree) (.pair (output r) (.bit true)) (fee r.entries+12) := by
  apply Call.body
  let env := TreeIO.frame body (r.tree atomTree) .nil
  have a : Within .arg env (.pair r.identity (PhysicalSignedPeelingCm.wordTree atomTree r.entries)) 2 := Within.arg
  have exactSplit := Within.app Within.lam a.right (split_counted r.entries env)
  exact ((a.left.mk exactSplit).mk Within.literal).mono (by omega)

theorem physical (r : Row StampedAtom) :
    block.Exec (TreeIO.state (r.tree atomTree) true) (TreeIO.state (output r) true) (price r) :=
  TreeIO.one (counted r)

theorem exact_rational (r : Row StampedAtom) (ctx : T) :
    Within T.arg.snd.fst (.pair (output r) ctx)
      (listTree BitYReconstruct.entryTree (rationalPart r.entries)) 4 := Within.arg.right.left

theorem exact_atoms (r : Row StampedAtom) (ctx : T) :
    Within T.arg.snd.snd (.pair (output r) ctx)
      (listTree signedAtomTree (atomPart r.entries)) 4 := Within.arg.right.right

end ExpandedSignedSplitCm

#print axioms ExpandedSignedSplitCm.physical
#print axioms ExpandedSignedSplitCm.exact_rational
#print axioms ExpandedSignedSplitCm.exact_atoms
