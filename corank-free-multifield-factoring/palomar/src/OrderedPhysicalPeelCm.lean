module

public import PhysicalSignedPeelingCm
public import BitTapePackWalk
public import Batteries.Tactic.OpenPrivate
import all PhysicalSignedPeelingCm
import all BitTapePackWalk

public section

/-! Feed the actual reached substitution frames to a retained signed
row in order. The physical row identity and sibling tapes survive the
whole walk. -/
noncomputable section
namespace OrderedPhysicalPeelCm

open BitTape BitXCode BitYCost BitTape.Packing
open FifthSignedSourceWord (RationalKey)
open SignedPeelingSubstitutionCm (Entry Key value peel)
open PhysicalSignedPeelingCm (Row wordTree substitutionFee)
open private config substituteBody substitutes from PhysicalSignedPeelingCm

set_option maxRecDepth 28000
set_option maxHeartbeats 700000

abbrev Rule (Atom : Type) := RationalKey × List (Entry Atom)

def ruleTree {Atom : Type} (encode : Atom → T) (rule : Rule Atom) :=
  config encode rule.1 rule.2

def frames {Atom : Type} (encode : Atom → T) (steps : List (Rule Atom)) :=
  batch (ruleTree encode) steps

@[expose] def peeled {Atom : Type} (row : Row Atom) (steps : List (Rule Atom)) : Row Atom :=
  ⟨row.row, row.ordinal, peel steps row.entries⟩

private theorem peeled_cons {Atom : Type} (row : Row Atom) (r : Rule Atom) (rs : List (Rule Atom)) :
    peeled row (r::rs) = peeled (row.after r.1 r.2) rs := by
  cases r
  rfl

private def body : T :=
  let ordinal := T.arg.snd.fst
  let es := T.arg.snd.snd
  let walked := T.app ((T.literal substituteBody).mk T.arg.fst) es
  .mk (.mk (.literal .nil) (ordinal.mk walked)) (.literal (.bit false))

def program : T := .pair body .nil

@[expose] def fee {Atom : Type} (r : Rule Atom) (row : Row Atom) :=
  substitutionFee r.1 r.2 row.entries+21

theorem step_call {Atom : Type} (encode : Atom → T) (r : Rule Atom) (row : Row Atom) :
    Call program (.pair (ruleTree encode r) (row.tree encode))
      (.pair (.pair .nil ((row.after r.1 r.2).tree encode)) (.bit false)) (fee r row) := by
  apply Call.body
  let env := TreeIO.frame body (.pair (ruleTree encode r) (row.tree encode)) .nil
  have input : Within T.arg env (.pair (ruleTree encode r) (row.tree encode)) 2 := Within.arg
  have identity : Within T.arg.snd.fst env row.identity 4 := input.right.left
  have es : Within T.arg.snd.snd env (wordTree encode row.entries) 4 := input.right.right
  have updated := Within.app (Within.literal.mk input.left) es (substitutes encode r.1 r.2 row.entries)
  exact ((Within.literal.mk (identity.mk updated)).mk Within.literal).mono (by unfold fee; omega)

/-- Bounds are paid for the actual intermediate rows, after each
earlier substitution has changed the term list. -/
inductive Fits {Atom : Type} (encode : Atom → T) (limit : ℕ) : List (Rule Atom) → Row Atom → Prop
  | done (row : Row Atom) : Fits encode limit [] row
  | next {r : Rule Atom} {rs : List (Rule Atom)} {row : Row Atom}
      (ruleWidth : TreeIO.width (ruleTree encode r) ≤ limit)
      (rowWidth : TreeIO.width (row.tree encode) ≤ limit)
      (nextWidth : TreeIO.width ((row.after r.1 r.2).tree encode) ≤ limit)
      (charge : fee r row ≤ limit)
      (rest : Fits encode limit rs (row.after r.1 r.2)) :
      Fits encode limit (r::rs) row

private theorem rounds {Atom : Type} {encode : Atom → T} {limit : ℕ} {rs : List (Rule Atom)} {row : Row Atom}
    (fits : Fits encode limit rs row) :
    Walk.Rounds program limit (frames encode rs) (row.tree encode) [] ((peeled row rs).tree encode) rs.length := by
  induction fits with
  | done row => exact Walk.Rounds.stop _
  | @next r rs row width before after budget fits ih =>
    have one : Walk.Step program limit (ruleTree encode r) (row.tree encode) []
        ((row.after r.1 r.2).tree encode) :=
      ⟨fee r row, step_call encode r row, budget, width, before, after, Nat.zero_le _⟩
    rw [peeled_cons]
    simpa only [frames, batch, List.flatMap_cons, List.nil_append, List.length_cons] using Walk.Rounds.step one ih

def block := Walk.block program

theorem exec {Atom : Type} {encode : Atom → T} {limit : ℕ} {rs : List (Rule Atom)} {row : Row Atom}
    (fits : Fits encode limit rs row) :
    block.Exec (Walk.place (frames encode rs) (row.tree encode) [])
      (Walk.place [] ((peeled row rs).tree encode) []) (Walk.price program limit rs.length) :=
  (rounds fits).exec

theorem identity_preserved {Atom : Type} (row : Row Atom) (rs : List (Rule Atom)) :
    (peeled row rs).identity = row.identity := by rfl

theorem value_preserved {Atom G : Type} [CommGroup G] (read : Key Atom → G)
    (row : Row Atom) (rs : List (Rule Atom)) (paid : ∀ r ∈ rs, value read r.2 = read (.inl r.1)) :
    value read (peeled row rs).entries = value read row.entries :=
  SignedPeelingSubstitutionCm.peel_value read rs row.entries paid

end OrderedPhysicalPeelCm

#print axioms OrderedPhysicalPeelCm.exec
#print axioms OrderedPhysicalPeelCm.value_preserved
