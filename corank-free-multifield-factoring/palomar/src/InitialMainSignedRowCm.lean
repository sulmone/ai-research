module

public import PhysicalSignedPeelingCm
public import CappedPrivateDescendantDemandCm
public import BitYReconstructEncounterNumbers
import all BitYReconstructEncounterNumbers
import all FullPrivateParityCm

public section

/-! Read the checked Main words and use each raw norm factor's
multiplicity as the exponent of its descendant word. -/
noncomputable section
namespace InitialMainSignedRowCm

open BitTape BitXCode BitYCost
open BitYPrivate (rowTree)
open BitTape.TreeIO (frame state)
open BitTape.Private
open BitYReconstructEncounter (pairCode pair_run minusCode minus_run arith)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open SignedPeelingSubstitutionCm (Entry scale value)
open PhysicalSignedPeelingCm (StampedAtom atomTree Row entryTree wordTree)
open FifthSignedSourceWord (RationalKey correction)

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2700000

abbrev SignedEntry := Entry StampedAtom
abbrev SignedRow := Row StampedAtom

@[expose] def factors (e : ℕ) (fs : SmallPart.Factors) : List SignedEntry :=
  fs.map (fun f => (.inl (.prime f.1), (e:ℤ)*(-(f.2:ℤ))))

@[expose] def terms (field i e : ℕ) (a : Atom) : List SignedEntry :=
  (.inl .sign, e) :: (.inl (.denominator field), e) ::
    (factors e a.rational ++ [(Sum.inr (α:=RationalKey) (⟨field,i,a⟩ : StampedAtom), (e:ℤ))])

@[expose] def words (field i e : ℕ) (w : Word) : List SignedEntry :=
  w.flatMap (terms field i e)

@[expose] def entries (field i : ℕ) (records : Records) : List SignedEntry :=
  records.flatMap fun r => words field i r.1.2 r.2

@[expose] def signedRow (field i : ℕ) (records : Records) : SignedRow :=
  ⟨i, i, entries field i records⟩

theorem terms_scale (field i e : ℕ) (a : Atom) :
    terms field i e a =
      scale (e:ℤ) (((correction field a).map (fun x => (Sum.inl x.1, x.2))) ++
        [(Sum.inr (α:=RationalKey) (⟨field,i,a⟩ : StampedAtom), (1:ℤ))]) := by
  simp [terms, scale, correction, factors, List.map_map, Function.comp_def, mul_comm]

/-- Every rational prime key comes from the stored rational factors
of a reached descendant atom. -/
theorem prime_origin {field i p : ℕ} {records : Records} {n : ℤ}
    (hit : (Sum.inl (.prime p), n) ∈ entries field i records) :
    ∃ row ∈ records, ∃ a ∈ row.2, ∃ m, (p,m) ∈ a.rational ∧ n=(row.1.2:ℤ)*(-(m:ℤ)) := by
  obtain ⟨row, present, term⟩ := List.mem_flatMap.mp hit
  obtain ⟨a, seen, factor⟩ := List.mem_flatMap.mp term
  simp only [terms, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at factor
  rcases factor with eq | eq | actual | eq
  · cases eq
  · cases eq
  · obtain ⟨⟨q,m⟩, membership, eq⟩ := List.mem_map.mp actual
    have qp : q = p := RationalKey.prime.inj (Sum.inl.inj (congrArg Prod.fst eq))
    subst q
    exact ⟨row, present, a, seen, m, membership, (congrArg Prod.snd eq).symm⟩
  · cases eq

private def natInt (n : T) := T.mk (.literal (.bit false)) n

private theorem nat_int {x ρ : T} {n c : ℕ} (h : Within x ρ (num n) c) :
    Within (natInt x) ρ (integer (n:ℤ)) (c+2) :=
  ((Within.literal (y:=.bit false)).mk h).mono (by omega)

private def rationalLabel (tag : ℕ) (val : T) : T :=
  .mk (.literal (.bit false))
    (.mk (pairCode (.literal (num tag)) val) ((T.literal (.tag tag)).mk val))

private def primeBody : T :=
  let f := T.arg.fst.fst
  let label := rationalLabel 1 f.fst
  let power := minusCode T.outer f.snd
  let rest := T.app .self (T.arg.fst.snd.mk T.arg.snd)
  .branch T.arg.fst T.arg.snd ((label.mk power).mk rest)

@[expose] def primeFee (e : ℕ) : SmallPart.Factors → ℕ
  | [] => 8
  | f::fs => primeFee e fs + arith f.1.size + arith (max e.size f.2.size) + 85

private theorem prime_run (e : ℕ) (fs : SmallPart.Factors) (tail : List SignedEntry) :
    Within primeBody (frame primeBody (.pair (Log.factorsTree fs) (wordTree atomTree tail)) (num e))
      (wordTree atomTree (factors e fs ++ tail)) (primeFee e fs) := by
  induction fs with
  | nil => exact (Within.arg.left.no Within.arg.right).mono (by simp only [primeFee]; omega)
  | cons f fs ih =>
    let ρ := frame primeBody (.pair (Log.factorsTree (f::fs)) (wordTree atomTree tail)) (num e)
    have x : Within .arg ρ (.pair (Log.factorsTree (f::fs)) (wordTree atomTree tail)) 2 := .arg
    have exp : Within .outer ρ (num e) 3 := .outer
    have first : Within T.arg.fst.fst.fst ρ (num f.1) 5 := x.left.left.left
    have m : Within T.arg.fst.fst.snd ρ (num f.2) 5 := x.left.left.right
    have label := pair_run (W:=f.1.size) (Within.literal (y:=num 1)) first
      ((by decide : (1:ℕ).size ≤ 2).trans (by omega)) (by omega)
    have key : Within (rationalLabel 1 T.arg.fst.fst.fst) ρ
        (PhysicalSignedPeelingCm.label atomTree (.inl (.prime f.1))) _ :=
      Within.literal.mk (label.mk (Within.literal.mk first))
    have signed := minus_run (W:=max e.size f.2.size) exp m (le_max_left _ _) (le_max_right _ _)
    have rest := Within.app Within.self (x.left.right.mk x.right) ih
    have whole := x.left.yes (a:=T.arg.snd) ((key.mk signed).mk rest)
    exact whole.mono (by simp only [primeFee]; omega)

private def stamp (field i : T) (a : T) : T :=
  .mk (.literal (.bit true)) (.mk field (.mk i a))

private def wordBody : T :=
  let a := T.arg.fst.fst
  let cfg := T.outer
  let field := cfg.fst
  let exp := natInt cfg.snd.snd
  let tail := T.app .self (T.arg.fst.snd.mk T.arg.snd)
  let withAtom := ((stamp field cfg.snd.fst a).mk exp).mk tail
  let corrections := T.app ((T.literal primeBody).mk cfg.snd.snd)
    (a.snd.snd.fst.mk withAtom)
  let denom := (rationalLabel 2 field).mk exp
  let sign := (T.literal (PhysicalSignedPeelingCm.label atomTree (.inl .sign))).mk exp
  .branch T.arg.fst T.arg.snd (sign.mk (denom.mk corrections))

@[expose] def wordCfg (field i e : ℕ) := T.pair (num field) (.pair (num i) (num e))

@[expose] def wordFee (field e : ℕ) : Word → ℕ
  | [] => 8
  | a::w => wordFee field e w + primeFee e a.rational + arith field.size + 140

private theorem word_run (field i e : ℕ) (w : Word) (tail : List SignedEntry) :
    Within wordBody (frame wordBody (.pair (Log.wordTree w) (wordTree atomTree tail)) (wordCfg field i e))
      (wordTree atomTree (words field i e w ++ tail)) (wordFee field e w) := by
  induction w with
  | nil => exact (Within.arg.left.no Within.arg.right).mono (by simp only [wordFee]; omega)
  | cons a w ih =>
    let ρ := frame wordBody (.pair (Log.wordTree (a::w)) (wordTree atomTree tail)) (wordCfg field i e)
    have x : Within .arg ρ (.pair (Log.wordTree (a::w)) (wordTree atomTree tail)) 2 := .arg
    have cfg : Within .outer ρ (wordCfg field i e) 3 := .outer
    have m := nat_int cfg.right.right
    have stamped : Within (stamp T.outer.fst T.outer.snd.fst T.arg.fst.fst) ρ
        (PhysicalSignedPeelingCm.label atomTree (.inr ⟨field,i,a⟩)) _ :=
      Within.literal.mk (cfg.left.mk (cfg.right.left.mk x.left.left))
    have after := Within.app Within.self (x.left.right.mk x.right) ih
    let term : SignedEntry := (.inr ⟨field,i,a⟩,e)
    have rest := (stamped.mk m).mk after
    have rationals := Within.app (Within.literal.mk cfg.right.right)
      (x.left.left.right.right.left.mk rest)
      (prime_run e a.rational (term :: (words field i e w ++ tail)))
    have pair := pair_run (W:=field.size) (Within.literal (y:=num 2)) cfg.left
      ((by decide : (2:ℕ).size ≤ 2).trans (by omega)) (by omega)
    have den : Within (rationalLabel 2 T.outer.fst) ρ
        (PhysicalSignedPeelingCm.label atomTree (.inl (.denominator field))) _ :=
      Within.literal.mk (pair.mk (Within.literal.mk cfg.left))
    have sign := Within.literal (ρ:=ρ) (y:=PhysicalSignedPeelingCm.label atomTree (.inl .sign))
    have all := x.left.yes (a:=T.arg.snd) ((sign.mk m).mk ((den.mk m).mk rationals))
    simpa only [words, List.flatMap_cons, terms, List.cons_append, List.append_assoc,
      List.singleton_append, List.nil_append, wordBody, ρ, entryTree, wordTree, BitYPrivate.listTree, List.foldr_cons, term] using
      all.mono (by simp only [wordFee]; omega)

private def recordsBody : T :=
  let r := T.arg.fst
  let tail := T.app .self T.arg.snd
  let cfg := T.outer.fst.mk (T.outer.snd.mk r.fst.snd)
  .branch .arg (.literal .nil) (.app ((T.literal wordBody).mk cfg) (r.snd.mk tail))

@[expose] def entriesFee (field : ℕ) : Records → ℕ
  | [] => 8
  | r::rs => entriesFee field rs + wordFee field r.1.2 r.2 + 45

private theorem records_run (field i : ℕ) (rs : Records) :
    Within recordsBody (frame recordsBody (Log.recordsTree rs) (.pair (num field) (num i)))
      (wordTree atomTree (entries field i rs)) (entriesFee field rs) := by
  induction rs with
  | nil => exact (Within.arg.no Within.literal).mono (by simp only [entriesFee]; omega)
  | cons r rs ih =>
    let ρ := frame recordsBody (Log.recordsTree (r::rs)) (.pair (num field) (num i))
    have x : Within .arg ρ (Log.recordsTree (r::rs)) 2 := .arg
    have cfg : Within .outer ρ (.pair (num field) (num i)) 3 := .outer
    have rest := Within.app Within.self x.right ih
    have tag := cfg.left.mk (cfg.right.mk x.left.left.right)
    have ran := Within.app (Within.literal.mk tag) (x.left.right.mk rest)
      (word_run field i r.1.2 r.2 (entries field i rs))
    exact (x.yes ran).mono (by simp only [entriesFee]; omega)

variable {N : ℕ}

@[expose] def input (field lo hi i : ℕ) (row : CappedPrivateDescendantSlotCm.Row N)
    (o : Outcome N Records) : T :=
  .pair (num field) (.pair row.archive (PrivateDescendantTagsCm.output lo hi i o))

@[expose] def signed {N : ℕ} (field i : ℕ) : Outcome N Records → T
  | .row rs => .pair ((signedRow field i rs).tree atomTree) .nil
  | _ => .nil

@[expose] def output (field lo hi i : ℕ) (row : CappedPrivateDescendantSlotCm.Row N)
    (o : Outcome N Records) : T :=
  .pair (.pair (rowTree row.original) (PrivateDescendantTagsCm.output lo hi i o)) (signed field i o)

private def body : T :=
  let data := T.arg.snd
  let r := data.snd.fst
  let id := r.fst
  let o := r.snd
  let row := data.fst.snd.fst.fst
  let entries := T.app ((T.literal recordsBody).mk (T.arg.fst.mk id)) o.snd
  let printed := ((id.mk id).mk entries).mk (.literal .nil)
  let empty := T.literal .nil
  let signed := T.branch o.fst empty (T.branch o.fst.snd printed empty)
  ((row.mk data.snd).mk signed).mk (.literal (.bit true))

def program := T.pair body .nil
def block := TreeIO.body program

@[expose] def steps (field : ℕ) : Outcome N Records → ℕ
  | .row rs => entriesFee field rs + 110
  | _ => 110

theorem counted (field lo hi i : ℕ) (row : CappedPrivateDescendantSlotCm.Row N)
    (o : Outcome N Records) :
    Call program (input field lo hi i row o) (.pair (output field lo hi i row o) (.bit true))
      (steps field o) := by
  apply Call.body
  let ρ := frame body (input field lo hi i row o) .nil
  have x : Within .arg ρ (input field lo hi i row o) 2 := .arg
  have receipt := x.right.right
  have raw := x.right.left.right.left.left
  have old := raw.mk receipt
  have packed := receipt.left.right
  cases o with
  | failed =>
    exact ((old.mk (packed.left.no Within.literal)).mk Within.literal).mono (by simp only [steps]; omega)
  | factor d proper =>
    exact ((old.mk (packed.left.yes (packed.left.right.yes Within.literal))).mk Within.literal).mono
      (by simp only [steps]; omega)
  | row rs =>
    have id := receipt.left.left
    have content := Within.app (Within.literal.mk (x.left.mk id)) packed.right
      (records_run field i rs)
    have result := ((id.mk id).mk content).mk (Within.literal (y:=T.nil))
    exact ((old.mk (packed.left.yes (packed.left.right.no result))).mk Within.literal).mono
      (by simp only [steps]; omega)

def price (field lo hi i : ℕ) (row : CappedPrivateDescendantSlotCm.Row N) (o : Outcome N Records) :=
  TreeIO.bill program (input field lo hi i row o) (output field lo hi i row o) true (steps field o)

theorem run (field lo hi i : ℕ) (row : CappedPrivateDescendantSlotCm.Row N) (o : Outcome N Records) :
    block.Exec (state (input field lo hi i row o) true) (state (output field lo hi i row o) true)
      (price field lo hi i row o) :=
  TreeIO.one (counted field lo hi i row o)

end InitialMainSignedRowCm

#print axioms InitialMainSignedRowCm.run
#print axioms InitialMainSignedRowCm.prime_origin
