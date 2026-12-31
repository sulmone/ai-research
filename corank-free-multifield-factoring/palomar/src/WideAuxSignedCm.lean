module

public import WideAuxFibreCm
public import InitialMainSignedValueCm
public import OrderedPhysicalPeelCm
public import Batteries.Tactic.OpenPrivate
public import WideAuxSourceCm
import all WideAuxSourceCm
public import PhysicalSignedPeelingCm
import all PhysicalSignedPeelingCm
public import InitialMainSignedRowCm
import all InitialMainSignedRowCm
import all OrderedPhysicalPeelCm

public section

/-! Emit the reached wide replacement at the original high Main key.
Only the restored source tag is removed from the correction; each
actual full atom and its field stamp survive. -/
noncomputable section
namespace WideAuxSignedCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (frame state)
open BitTape.Private.Source (outTree)
open BitTape.Public (Field)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open FifthSignedSourceWord (RationalKey)
open PhysicalSignedPeelingCm (StampedAtom atomTree wordTree)
open InitialMainSignedRowCm (SignedEntry words factors)
open OrderedPhysicalPeelCm (Rule ruleTree)
open BitYReconstructEncounter (pairCode pair_run arith)
open private prepare from WideAuxSourceCm
open private config from PhysicalSignedPeelingCm
open private wordBody word_run primeBody prime_run rationalLabel stamp from InitialMainSignedRowCm

set_option autoImplicit false
set_option maxRecDepth 26500
set_option maxHeartbeats 3550000

variable {N k : ℕ}

@[expose] def headTerms (occurrence i : ℕ) (a : Atom) (rat : SmallPart.Factors) : List SignedEntry :=
  (.inl .sign,1)::(.inl (.denominator occurrence),1)::
    (factors 1 rat ++ [(Sum.inr (α:=RationalKey) (⟨occurrence,i,a⟩ : StampedAtom), (1:ℤ))])

@[expose] def terms (occurrence i : ℕ) : Word → List SignedEntry
  | [] => []
  | a::rest => headTerms occurrence i a a.rational.tail ++ words occurrence i 1 rest

@[expose] def rule (occurrence i p : ℕ) (w : Word) : Rule StampedAtom := (.prime p,terms occurrence i w)

@[expose] def output (occurrence i p : ℕ) (o : Outcome N Word) : T :=
  .pair (WideAuxSourceCm.receipt occurrence i p o)
    (match o with | .row w => .pair (ruleTree atomTree (rule occurrence i p w)) .nil | _ => .nil)

private def noneBody : T :=
  let old := T.arg.snd
  let raw := (old.fst.fst.mk (old.fst.snd.mk old.snd.fst)).mk T.arg.fst
  (raw.mk (.literal .nil)).mk (.literal (.bit false))

private def signedBody : T :=
  let reply := T.arg.fst
  let old := T.arg.snd
  let id := old.fst.fst
  let prime := old.fst.snd
  let field := old.snd.fst
  let raw := (id.mk (prime.mk field)).mk reply
  let word := reply.snd
  let atom := word.fst
  let cfg := field.mk (id.mk (.literal (num 1)))
  let tail := T.app ((T.literal wordBody).mk cfg) (word.snd.mk (.literal .nil))
  let signedAtom := ((stamp field id atom).mk (.literal (integer 1))).mk tail
  let parts := T.app ((T.literal primeBody).mk (.literal (num 1)))
    (atom.snd.snd.fst.snd.mk signedAtom)
  let denom := (rationalLabel 2 field).mk (.literal (integer 1))
  let sign := (T.literal (PhysicalSignedPeelingCm.label atomTree (.inl .sign))).mk (.literal (integer 1))
  let word := sign.mk (denom.mk parts)
  let target := pairCode (.literal (num 1)) prime
  let resolved := ((target.mk word).mk (.literal .nil))
  let keep := (raw.mk resolved).mk (.literal (.bit false))
  .branch reply.fst noneBody (.branch reply.fst.snd keep noneBody)

def close : T := .pair signedBody .nil

@[expose] def fee (occurrence p : ℕ) : Outcome N Word → ℕ
  | .row [] => 350
  | .row (a::rest) =>
    InitialMainSignedRowCm.wordFee occurrence 1 rest + InitialMainSignedRowCm.primeFee 1 a.rational.tail +
      arith occurrence.size + arith p.size + 350
  | _ => 350

theorem close_row (f : Field N) (occurrence i p : ℕ) (a : Atom) (tail : Word)
    (rat : SmallPart.Factors) (head : a.rational=(p,1)::rat) :
    Call close (.pair (outTree (.row (a::tail) : Outcome N Word)) (WideAuxSourceCm.input f occurrence i p))
      (.pair (output occurrence i p (.row (a::tail) : Outcome N Word)) (.bit false))
      (fee occurrence p (.row (a::tail) : Outcome N Word)) := by
  apply Call.body
  let data := T.pair (outTree (.row (a::tail) : Outcome N Word)) (WideAuxSourceCm.input f occurrence i p)
  let ρ := frame signedBody data .nil
  have x : Within .arg ρ data 2 := .arg
  have id := x.right.left.left
  have prime := x.right.left.right
  have field := x.right.right.left
  have aTree := x.left.right.left
  have tailTree := x.left.right.right
  have raw := (id.mk (prime.mk field)).mk x.left
  have cfg := field.mk (id.mk (Within.literal (y:=num 1)))
  have tail' := Within.app (Within.literal.mk cfg) (tailTree.mk Within.literal)
    (word_run occurrence i 1 tail [])
  have exactTail := List.append_nil (words occurrence i 1 tail)
  rw [exactTail] at tail'
  have stamped : Within (stamp T.arg.snd.snd.fst T.arg.snd.fst.fst T.arg.fst.snd.fst) ρ
      (PhysicalSignedPeelingCm.label atomTree (.inr ⟨occurrence,i,a⟩)) _ :=
    Within.literal.mk (field.mk (id.mk aTree))
  have signed := (stamped.mk (Within.literal (y:=integer 1))).mk tail'
  have rats := aTree.right.right.left
  rw [head] at rats
  let term : SignedEntry := (.inr ⟨occurrence,i,a⟩,1)
  have parts := Within.app (Within.literal.mk (Within.literal (y:=num 1)))
    (rats.right.mk signed) (prime_run 1 rat (term :: words occurrence i 1 tail))
  have denomCode := pair_run (W:=occurrence.size) (Within.literal (y:=num 2)) field
    ((by decide : (2:ℕ).size≤2).trans (by omega)) (by omega)
  have denom : Within (rationalLabel 2 T.arg.snd.snd.fst) ρ
      (PhysicalSignedPeelingCm.label atomTree (.inl (.denominator occurrence))) _ :=
    Within.literal.mk (denomCode.mk (Within.literal.mk field))
  have sign := Within.literal (ρ:=ρ) (y:=PhysicalSignedPeelingCm.label atomTree (.inl .sign))
  have e := (sign.mk (Within.literal (y:=integer 1))).mk ((denom.mk (Within.literal (y:=integer 1))).mk parts)
  have target := pair_run (W:=p.size) (Within.literal (y:=num 1)) prime
    ((by decide : (1:ℕ).size≤2).trans (by omega)) (by omega)
  have printed := (raw.mk ((target.mk e).mk (Within.literal (y:=T.nil)))).mk (Within.literal (y:=T.bit false))
  have keep := x.left.left.yes (a:=noneBody) (x.left.left.right.no (b:=noneBody) printed)
  change Within signedBody ρ _ _
  simpa only [signedBody, output, rule, ruleTree, terms, headTerms, head, List.tail_cons, wordTree,
    config, LiteralPublicRational.code, RetainedColumnCodes.rational, List.cons_append,
    List.append_assoc, BitYPrivate.listTree, List.foldr_cons, List.foldr_nil,
    List.singleton_append, List.nil_append, PhysicalSignedPeelingCm.entryTree, term,
    WideAuxSourceCm.receipt] using keep.mono (show _ ≤ fee occurrence p (.row (a::tail) : Outcome N Word) by
      simp only [fee, head, List.tail_cons]; omega)

theorem close_other (f : Field N) (occurrence i p : ℕ) (o : Outcome N Word)
    (notRow : ∀ w, o ≠ .row w) :
    Call close (.pair (outTree o) (WideAuxSourceCm.input f occurrence i p))
      (.pair (output occurrence i p o) (.bit false)) (fee occurrence p o) := by
  apply Call.body
  let data := T.pair (outTree o) (WideAuxSourceCm.input f occurrence i p)
  let ρ := frame signedBody data .nil
  have x : Within .arg ρ data 2 := .arg
  have id := x.right.left.left
  have prime := x.right.left.right
  have field := x.right.right.left
  have raw := (id.mk (prime.mk field)).mk x.left
  have keep := (raw.mk (Within.literal (y:=T.nil))).mk (Within.literal (y:=T.bit false))
  cases o with
  | failed =>
    unfold signedBody
    exact (x.left.left.no keep).mono (by simp [fee])
  | factor d proper =>
    unfold signedBody
    exact (x.left.left.yes (x.left.left.right.yes keep)).mono (by simp [fee])
  | row w => exact (notRow w rfl).elim

def block := Suspend.step prepare close Sharp.auxiliary

def price (f : Field N) (occurrence i p : ℕ) (o : Outcome N Word) (sourceWork : ℕ) :=
  Suspend.roundFee prepare close (WideAuxSourceCm.input f occurrence i p) (f.root p) (outTree o)
    (output occurrence i p o) true false 30 (fee occurrence p o) sourceWork

theorem run (f : Field N) (resident : WideAuxFibreCm.Fibre f k) (occurrence i p : ℕ)
    (fits : p.size ≤ BitTape.Public.bound k N) {bits tail : List Bool} {o : Outcome N Word}
    (hit : f.top p bits=some (o,tail)) :
    ∃ used, bits=used++tail ∧
      block.Exec (state (WideAuxSourceCm.input f occurrence i p) true) (state (output occurrence i p o) false)
        used (price f occurrence i p o (WideAuxSourceCm.work k N)) := by
  have begin : Call prepare (WideAuxSourceCm.input f occurrence i p) (.pair (f.root p) (.bit true)) 30 := by
    apply Call.body
    exact (((Within.literal.mk Within.arg.right.right).mk
      (Within.arg.left.right.mk Within.literal)).mk Within.literal).mono (by decide)
  obtain ⟨used, suffix, _, ran⟩ := WideAuxSourceCm.leaf f resident.valid p fits hit
  have done : Call close (.pair (outTree o) (WideAuxSourceCm.input f occurrence i p))
      (.pair (output occurrence i p o) (.bit false)) (fee occurrence p o) := by
    cases o with
    | failed => exact close_other f occurrence i p .failed (by nofun)
    | factor d proper => exact close_other f occurrence i p (.factor d proper) (by nofun)
    | row word =>
      obtain ⟨a, es, rat, w, e, _, _⟩ := WideAuxFibreCm.shape f resident hit
      subst word
      exact close_row f occurrence i p a es rat e
  exact ⟨used,suffix,Suspend.go begin ran done⟩

end WideAuxSignedCm

#print axioms WideAuxSignedCm.run
