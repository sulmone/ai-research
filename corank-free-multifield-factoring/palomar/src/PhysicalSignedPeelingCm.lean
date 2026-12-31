module

public import SignedPeelingSubstitutionCm
public import BitYReconstructArith
public import BitYReconstructEntry
public import BitTapePrivateLog
public import BitYTrie
import all BitYReconstructArith
import all BitYReconstructEntry
import all BitTapePrivateLog
import all BitYTrie

public section

/-! Apply one reached ordered substitution to a physical signed row.
Retain its row identity and ordinal before any radix parity reduction. -/
noncomputable section
namespace PhysicalSignedPeelingCm

open BitTape BitXCode BitYCost
open FifthSignedSourceWord (RationalKey)
open SignedPeelingSubstitutionCm (Entry Key scale replace substitute)
open BitYPrivate (listTree)
open BitYReconstruct (keyTree mulInt mul_int)

set_option maxRecDepth 29000
set_option maxHeartbeats 830000

structure StampedAtom where
  field : ℕ
  ordinal : ℕ
  atom : MainInternalRequestLoop.Atom

@[expose] def atomTree (a : StampedAtom) : T :=
  .pair (num a.field) (.pair (num a.ordinal) (BitTape.Private.Log.atomTree a.atom))

@[expose] def label {Atom : Type} (encode : Atom → T) : Key Atom → T
  | .inl k => .pair (.bit false) (.pair (num (LiteralPublicRational.code k)) (keyTree k))
  | .inr a => .pair (.bit true) (encode a)

@[expose] def entryTree {Atom : Type} (encode : Atom → T) (e : Entry Atom) : T :=
  .pair (label encode e.1) (integer e.2)

@[expose] def wordTree {Atom : Type} (encode : Atom → T) (es : List (Entry Atom)) : T :=
  listTree (entryTree encode) es

structure Row (Atom : Type) where
  row : ℕ
  ordinal : ℕ
  entries : List (Entry Atom)

@[expose] def Row.identity {Atom : Type} (r : Row Atom) : T := .pair (num r.row) (num r.ordinal)

@[expose] def Row.tree {Atom : Type} (r : Row Atom) (encode : Atom → T) : T :=
  .pair r.identity (wordTree encode r.entries)

@[expose] def Row.after {Atom : Type} (r : Row Atom) (key : RationalKey) (word : List (Entry Atom)) : Row Atom :=
  ⟨r.row, r.ordinal, substitute key word r.entries⟩

private def scaleAppend : T :=
  let es := T.arg.fst
  let after := T.arg.snd
  let first := es.fst
  let current := first.fst.mk (mulInt first.snd .outer)
  let rest := T.app .self (es.snd.mk after)
  .branch es after (current.mk rest)

@[expose] def scaleFee {Atom : Type} (n : ℤ) : List (Entry Atom) → ℕ
  | [] => 8
  | e::es => scaleFee n es + BitYArithmetic.intMulCost e.2.natAbs.size n.natAbs.size + 35

private theorem scales {Atom : Type} (encode : Atom → T) (n : ℤ) (word tail : List (Entry Atom)) :
    Within scaleAppend
      (TreeIO.frame scaleAppend (.pair (wordTree encode word) (wordTree encode tail)) (integer n))
      (wordTree encode (scale n word ++ tail)) (scaleFee n word) := by
  induction word with
  | nil => exact (Within.arg.left.no Within.arg.right).mono (by simp [scaleFee])
  | cons e es ih =>
    let env := TreeIO.frame scaleAppend (.pair (wordTree encode (e::es)) (wordTree encode tail)) (integer n)
    have a : Within .arg env (.pair (.pair (entryTree encode e) (wordTree encode es)) (wordTree encode tail)) 2 :=
      Within.arg
    have exponent : Within .outer env (integer n) 3 := Within.outer
    have product := mul_int a.left.left.right exponent
    have rest := Within.app Within.self (a.left.right.mk a.right) ih
    have emitted := (a.left.left.left.mk product).mk rest
    exact (a.left.yes emitted).mono (by simp only [scaleFee]; omega)

private def matchCode : T :=
  T.app (T.app eqCode T.outer.fst) T.arg.fst.fst.snd.fst

private def keepEntry : T := T.arg.fst.mk (T.app .self T.arg.snd)

private def replaceEntry : T :=
  T.app ((T.literal scaleAppend).mk T.arg.fst.snd) (T.outer.snd.mk (T.app .self T.arg.snd))

private def substituteBody : T :=
  .branch .arg (.literal .nil) (.branch T.arg.fst.fst.fst (.branch matchCode keepEntry replaceEntry) keepEntry)

private def config {Atom : Type} (encode : Atom → T) (key : RationalKey) (word : List (Entry Atom)) : T :=
  .pair (num (LiteralPublicRational.code key)) (wordTree encode word)

@[expose] def substitutionFee {Atom : Type} (key : RationalKey) (word : List (Entry Atom)) : List (Entry Atom) → ℕ
  | [] => 8
  | (.inl candidate,n)::es =>
    substitutionFee key word es + 76 * min (LiteralPublicRational.code key).size
      (LiteralPublicRational.code candidate).size + 145 + (if key = candidate then scaleFee n word else 0)
  | (.inr _,_)::es => substitutionFee key word es + 20

private theorem substitutes {Atom : Type} (encode : Atom → T) (key : RationalKey)
    (word row : List (Entry Atom)) :
    Within substituteBody (TreeIO.frame substituteBody (wordTree encode row) (config encode key word))
      (wordTree encode (substitute key word row)) (substitutionFee key word row) := by
  induction row with
  | nil => exact (Within.arg.no Within.literal).mono (by simp [substitutionFee])
  | cons e rest ih =>
    rcases e with ⟨k,n⟩
    cases k with
    | inl candidate =>
      let e : Entry Atom := (.inl candidate,n)
      let env := TreeIO.frame substituteBody (wordTree encode (e::rest)) (config encode key word)
      have a : Within .arg env (.pair (entryTree encode e) (wordTree encode rest)) 2 := Within.arg
      have target : Within .outer env (config encode key word) 3 := Within.outer
      have tag : Within T.arg.fst.fst.fst env .nil 5 := a.left.left.left
      have numKey : Within T.arg.fst.fst.snd.fst env (num (LiteralPublicRational.code candidate)) 6 :=
        a.left.left.right.left
      have test := BitYPre.eq_apply target.left numKey
      have continued := Within.app Within.self a.right ih
      by_cases hit : key = candidate
      · have same : LiteralPublicRational.code key = LiteralPublicRational.code candidate :=
          congrArg LiteralPublicRational.code hit
        rw [decide_eq_true same] at test
        have after := Within.app (Within.literal.mk a.left.right) (target.right.mk continued)
          (scales encode n word (substitute key word rest))
        rw [substitute, List.flatMap_cons, replace, ite_eq_left hit]
        have result : Within substituteBody env (wordTree encode (scale n word ++ substitute key word rest)) _ :=
          Within.yes (a := .literal .nil) a (Within.no (b := keepEntry) tag (Within.yes (a := keepEntry) test after))
        exact result.mono (by simp only [substitutionFee, ite_eq_left hit]; omega)
      · have different : LiteralPublicRational.code key ≠ LiteralPublicRational.code candidate :=
          fun eq => hit (RetainedColumnCodes.rational_injective eq)
        rw [decide_eq_false different] at test
        rw [substitute, List.flatMap_cons, replace, ite_eq_right hit, List.singleton_append]
        have result : Within substituteBody env (wordTree encode (e :: substitute key word rest)) _ :=
          Within.yes (a := .literal .nil) a (Within.no (b := keepEntry) tag
            (Within.no (b := replaceEntry) test (a.left.mk continued)))
        exact result.mono (by simp only [substitutionFee, ite_eq_right hit]; omega)
    | inr atom =>
      let e : Entry Atom := (.inr atom,n)
      let env := TreeIO.frame substituteBody (wordTree encode (e::rest)) (config encode key word)
      have a : Within .arg env (.pair (entryTree encode e) (wordTree encode rest)) 2 := Within.arg
      have tag : Within T.arg.fst.fst.fst env (.bit true) 5 := a.left.left.left
      have tail := Within.app Within.self a.right ih
      rw [substitute, List.flatMap_cons, replace, List.singleton_append]
      have result : Within substituteBody env (wordTree encode (e :: substitute key word rest)) _ :=
        Within.yes (a := .literal .nil) a
          (Within.yes (a := .branch matchCode keepEntry replaceEntry) tag (a.left.mk tail))
      exact result.mono (by simp only [substitutionFee]; omega)

def input {Atom : Type} (encode : Atom → T) (key : RationalKey) (word : List (Entry Atom))
    (row : Row Atom) := T.pair (config encode key word) (row.tree encode)

private def runBody : T :=
  let walked := T.app (T.mk (.literal substituteBody) T.arg.fst) T.arg.snd.snd
  .mk (T.arg.snd.fst.mk walked) (.literal (.bit true))

def program : T := .pair runBody .nil
def block := TreeIO.body program

def price {Atom : Type} (encode : Atom → T) (key : RationalKey) (word : List (Entry Atom))
    (row : Row Atom) :=
  TreeIO.bill program (input encode key word row) ((row.after key word).tree encode) true
    (substitutionFee key word row.entries+20)

theorem counted {Atom : Type} (encode : Atom → T) (key : RationalKey) (word : List (Entry Atom))
    (row : Row Atom) :
    Call program (input encode key word row) (.pair ((row.after key word).tree encode) (.bit true))
      (substitutionFee key word row.entries+20) := by
  apply Call.body
  let env := TreeIO.frame runBody (input encode key word row) .nil
  have arg : Within .arg env (.pair (config encode key word) (row.tree encode)) 2 := Within.arg
  have identity : Within T.arg.snd.fst env row.identity 4 := arg.right.left
  have contents : Within T.arg.snd.snd env (wordTree encode row.entries) 4 := arg.right.right
  have ran := Within.app (Within.literal.mk arg.left) contents (substitutes encode key word row.entries)
  exact ((identity.mk ran).mk Within.literal).mono (by omega)

theorem physical {Atom : Type} (encode : Atom → T) (key : RationalKey) (word : List (Entry Atom))
    (row : Row Atom) :
    block.Exec (TreeIO.state (input encode key word row) true)
      (TreeIO.state ((row.after key word).tree encode) true) (price encode key word row) :=
  TreeIO.one (counted encode key word row)

theorem identity_preserved {Atom : Type} (key : RationalKey) (word : List (Entry Atom)) (row : Row Atom) :
    (row.after key word).identity = row.identity := by rfl

theorem value_preserved {Atom G : Type} [CommGroup G] (read : Key Atom → G)
    (key : RationalKey) (word : List (Entry Atom)) (row : Row Atom)
    (reached : SignedPeelingSubstitutionCm.value read word = read (.inl key)) :
    SignedPeelingSubstitutionCm.value read (row.after key word).entries =
      SignedPeelingSubstitutionCm.value read row.entries :=
  SignedPeelingSubstitutionCm.preserve_value read key word row.entries reached

@[expose] def parityWeight {Atom : Type} (code : Key Atom → ℕ) (key : Key Atom) (word : List (Entry Atom)) : ZMod 2 :=
  SparseParityRuns.weight code key (word.map fun e => (e.1,(e.2 : ZMod 2)))

theorem scaled_parity {Atom : Type} (code : Key Atom → ℕ) (key : Key Atom) (word : List (Entry Atom)) (n : ℤ) :
    parityWeight code key (scale n word) = parityWeight code key word * (n : ZMod 2) := by
  induction word with
  | nil => simp [parityWeight, SparseParityRuns.weight, scale]
  | cons e es ih =>
    simp only [parityWeight, scale, List.map_cons, SparseParityRuns.weight, List.sum_cons, List.map_map,
      Function.comp_def, Int.cast_mul] at ih ⊢
    rw [ih, add_mul]
    by_cases h : code e.1 = code key <;> simp [h]

@[expose] def dictionaryInput {Atom : Type} (encode : Atom → T) (key : RationalKey) (dictionary : T) (row : Row Atom) :=
  T.pair (.pair (num (LiteralPublicRational.code key)) dictionary) (row.tree encode)

private def findWord : T :=
  .app (.lam BitYTrie.readBody) (T.arg.fst.snd.mk T.arg.fst.fst)

private def afterLookup : T :=
  let old := T.outer.fst
  let row := old.snd
  let config := old.fst.fst.mk T.arg.fst
  let updated := T.app ((T.literal substituteBody).mk config) row.snd
  .branch .arg (row.mk (.literal (.bit false))) ((row.fst.mk updated).mk (.literal (.bit true)))

private def lookupBody : T := .app (.lam afterLookup) findWord

def dictionaryProgram : T := .pair lookupBody .nil

def dictionaryBlock := TreeIO.body dictionaryProgram

@[expose] def dictionaryFee {Atom : Type} (key : RationalKey) (word : List (Entry Atom)) (row : Row Atom) :=
  substitutionFee key word row.entries + 22*(LiteralPublicRational.code key).size + 60

private theorem found_word {Atom : Type} (encode : Atom → T) (key : RationalKey) (dictionary : T)
    (row : Row Atom) :
    Within findWord (TreeIO.frame lookupBody (dictionaryInput encode key dictionary row) .nil)
      (BitYTrie.read dictionary (LiteralPublicRational.code key)) (22*(LiteralPublicRational.code key).size+19) := by
  let env := TreeIO.frame lookupBody (dictionaryInput encode key dictionary row) .nil
  have arg : Within .arg env
      (.pair (.pair (num (LiteralPublicRational.code key)) dictionary) (row.tree encode)) 2 := Within.arg
  obtain ⟨spent, le, pair⟩ := arg.left.right.mk arg.left.left
  exact ⟨_,by omega,BitYTrie.read_app pair⟩

/-- Apply a word read at the rational key from the actual resident
dictionary. The physical row output retains the original row address. -/
theorem dictionary_exec {Atom : Type} (encode : Atom → T) (key : RationalKey) (dictionary : T)
    (word : List (Entry Atom)) (row : Row Atom)
    (reached : BitYTrie.read dictionary (LiteralPublicRational.code key) = .pair (wordTree encode word) .nil) :
    dictionaryBlock.Exec (TreeIO.state (dictionaryInput encode key dictionary row) true)
      (TreeIO.state ((row.after key word).tree encode) true)
      (TreeIO.bill dictionaryProgram (dictionaryInput encode key dictionary row) ((row.after key word).tree encode)
        true (dictionaryFee key word row)) := by
  apply TreeIO.one
  apply Call.body
  let raw := dictionaryInput encode key dictionary row
  let base := TreeIO.frame lookupBody raw .nil
  let ready := TreeIO.frame afterLookup (.pair (wordTree encode word) .nil) base
  have searched := found_word encode key dictionary row
  rw [reached] at searched
  have old : Within T.outer.fst ready (.pair (.pair (num (LiteralPublicRational.code key)) dictionary) (row.tree encode)) 4 :=
    Within.outer.left
  have located : Within T.arg ready (.pair (wordTree encode word) .nil) 2 := Within.arg
  have header : Within T.outer.fst.snd.fst ready row.identity 6 := old.right.left
  have input : Within T.outer.fst.snd.snd ready (wordTree encode row.entries) 6 := old.right.right
  have updated := Within.app (Within.literal.mk (old.left.left.mk located.left)) input
    (substitutes encode key word row.entries)
  exact (Within.app Within.lam searched (located.yes ((header.mk updated).mk Within.literal))).mono
    (by unfold dictionaryFee; omega)

/-- Missing dictionary entries leave the complete row untouched and
return a false continuation flag. -/
theorem dictionary_miss {Atom : Type} (encode : Atom → T) (key : RationalKey) (dictionary : T)
    (row : Row Atom) (missing : BitYTrie.read dictionary (LiteralPublicRational.code key) = .nil) :
    dictionaryBlock.Exec (TreeIO.state (dictionaryInput encode key dictionary row) true)
      (TreeIO.state (row.tree encode) false)
      (TreeIO.bill dictionaryProgram (dictionaryInput encode key dictionary row) (row.tree encode) false
        (22*(LiteralPublicRational.code key).size+40)) := by
  apply TreeIO.one
  apply Call.body
  let base := TreeIO.frame lookupBody (dictionaryInput encode key dictionary row) .nil
  let ready := TreeIO.frame afterLookup .nil base
  have searched := found_word encode key dictionary row
  rw [missing] at searched
  have old : Within T.outer.fst ready (.pair (.pair (num (LiteralPublicRational.code key)) dictionary) (row.tree encode)) 4 :=
    Within.outer.left
  have absent : Within T.arg ready .nil 2 := Within.arg
  exact (Within.app Within.lam searched (absent.no (old.right.mk Within.literal))).mono (by omega)

end PhysicalSignedPeelingCm

#print axioms PhysicalSignedPeelingCm.physical
#print axioms PhysicalSignedPeelingCm.identity_preserved
#print axioms PhysicalSignedPeelingCm.value_preserved
#print axioms PhysicalSignedPeelingCm.scaled_parity
#print axioms PhysicalSignedPeelingCm.dictionary_exec
#print axioms PhysicalSignedPeelingCm.dictionary_miss
