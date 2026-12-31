module

public import PrivateArchiveCapMountCm
public import FullPrivateParityCm
public import BitYTrie
public import BitTapePackWalk
import all BitYTrie
import all BitTapePackWalk
import all FullPrivateParityCm

public section

/-! Read the preserved full exponents from the actual capped private
archive and emit one completion bit per chronological row. -/
noncomputable section
namespace PrivateCompletionMaskCm

open BitTape BitXCode BitYCost BitTape.Packing
open BitYPrivate (factorsTree)
open BitTape.Packing.Walk (cells)

set_option maxRecDepth 29000
set_option maxHeartbeats 850000

abbrev Row := TenScreenPrivateParityCm.Row
abbrev Certificate := ℕ × T

@[expose] def find (prime : ℕ) : List Certificate → Option T
  | [] => none
  | c::cs => if prime = c.1 then some c.2 else find prime cs

@[expose] def dictionary : List Certificate → T
  | [] => .nil
  | c::cs => BitYTrie.write (dictionary cs) c.1 (.pair c.2 .nil)

@[expose] def covered (certs : List Certificate) (prime : ℕ) : Bool := (find prime certs).isSome

theorem dictionary_read (certs : List Certificate) (prime : ℕ) :
    BitYTrie.read (dictionary certs) prime = (find prime certs).elim T.nil (fun c => .pair c .nil) := by
  induction certs with
  | nil => exact BitYTrie.read_nil prime
  | cons c cs ih =>
    by_cases same : prime = c.1
    · simp only [dictionary, find, BitYTrie.read_write, same, ite_true, Option.elim_some]
    · simp only [dictionary, find, BitYTrie.read_write, same, ite_false, ih]

@[expose] def complete (certs : List Certificate) (r : Row) : Bool :=
  r.factors.all (fun p => covered certs p.1)

@[expose] def mask (certs : List Certificate) (rs : List Row) := bits (rs.map (complete certs))

theorem complete_iff (certs : List Certificate) (r : Row) :
    complete certs r = true ↔ ∀ p ∈ r.factors, ∃ witness, find p.1 certs = some witness := by
  simp only [complete, List.all_eq_true, covered, Option.isSome_iff_exists]

private def allBody : T :=
  let present := T.app (.lam BitYTrie.readBody) (.mk .outer T.arg.fst.fst)
  let rest := T.app .self T.arg.snd
  .branch .arg (.literal (.bit true)) (.branch present (.literal (.bit false)) rest)

@[expose] def factorFee : SmallPart.Factors → ℕ
  | [] => 5
  | p::ps => factorFee ps + 22*p.1.size + 35

private theorem all_counted (certs : List Certificate) (fs : SmallPart.Factors) :
    Within allBody (.pair (factorsTree fs) (.pair allBody (dictionary certs)))
      (.bit (fs.all (fun p => covered certs p.1))) (factorFee fs) := by
  induction fs with
  | nil =>
    exact (Within.arg.no Within.literal).mono (by decide)
  | cons p ps ih =>
    let e := T.pair (factorsTree (p::ps)) (.pair allBody (dictionary certs))
    have arg : Within T.arg e (factorsTree (p::ps)) 2 := Within.arg
    have ctx : Within T.outer e (dictionary certs) 3 := Within.outer
    have searched : Within (T.app (.lam BitYTrie.readBody) (.mk .outer T.arg.fst.fst)) e
        (BitYTrie.read (dictionary certs) p.1) (22*p.1.size+18) := by
      obtain ⟨cost, fit, run⟩ := ctx.mk arg.left.left
      exact ⟨_,by omega,BitYTrie.read_app run⟩
    rw [dictionary_read] at searched
    have next := Within.app (Within.self (x := factorsTree (p::ps))) arg.right ih
    cases efind : find p.1 certs with
    | none =>
      rw [efind] at searched
      have failed : (p::ps).all (fun a => covered certs a.1) = false := by
        simp [covered, efind]
      rw [failed]
      exact (arg.yes (searched.no Within.literal)).mono (by simp only [factorFee]; omega)
    | some witness =>
      rw [efind] at searched
      have hit : (p::ps).all (fun a => covered certs a.1) = ps.all (fun a => covered certs a.1) := by
        simp [covered, efind]
      rw [hit]
      exact (arg.yes (searched.yes next)).mono (by simp only [factorFee]; omega)

@[expose] def record (r : Row) := CorrectedPrivateSurveyCm.input (.inl (FullPrivateParityCm.augmented r))

private def check : T :=
  let factors := T.arg.fst.snd.fst.snd
  let code := T.mk (.literal allBody) T.arg.snd
  T.app code factors

private def emitBody : T :=
  .mk (.mk (.mk check (.literal .nil)) T.arg.snd) (.literal (.bit false))

def program : T := .pair emitBody .nil

@[expose] def rowFee (r : Row) := factorFee r.factors + 24

theorem row_call (certs : List Certificate) (r : Row) :
    Call program (.pair (record r) (dictionary certs))
      (.pair (.pair (cells [.bit (complete certs r)]) (dictionary certs)) (.bit false)) (rowFee r) := by
  apply Call.body
  let env := TreeIO.frame emitBody (.pair (record r) (dictionary certs)) .nil
  have input : Within T.arg env (.pair (record r) (dictionary certs)) 2 := Within.arg
  have fs : Within T.arg.fst.snd.fst.snd env (factorsTree r.factors) 6 := input.left.right.left.right
  have found := Within.app ((Within.literal (y := allBody)).mk input.right) fs (all_counted certs r.factors)
  exact (((found.mk Within.literal).mk input.right).mk Within.literal).mono (by unfold rowFee; omega)

@[expose] def room (certs : List Certificate) (rs : List Row) : ℕ :=
  max 1 (max (TreeIO.width (dictionary certs))
    ((rs.map (fun r => max (TreeIO.width (record r)) (rowFee r))).foldr max 0))

private theorem max_mem (xs : List ℕ) (v : ℕ) (h : v ∈ xs) : v ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact le_max_left _ _
    · exact (ih tail).trans (le_max_right _ _)

theorem room_row (certs : List Certificate) (rs : List Row) (r : Row) (h : r ∈ rs) :
    TreeIO.width (record r) ≤ room certs rs ∧ rowFee r ≤ room certs rs := by
  have bound := max_mem _ _ (List.mem_map_of_mem (f := fun r => max (TreeIO.width (record r)) (rowFee r)) h)
  have total := bound.trans (le_max_right (TreeIO.width (dictionary certs)) _)
  exact ⟨(le_max_left _ _).trans (total.trans (le_max_right 1 _)),
    (le_max_right _ _).trans (total.trans (le_max_right 1 _))⟩

private theorem mask_eq (certs : List Certificate) (rs : List Row) :
    rs.flatMap (fun r => [.bit (complete certs r)]) = mask certs rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (List.cons _) ih

private theorem walked (certs : List Certificate) (rs : List Row) :
    (Walk.block program).Exec (Walk.place (batch record rs) (dictionary certs) [])
      (Walk.place (mask certs rs) (dictionary certs) []) (Walk.price program (room certs rs) rs.length) := by
  have ctx : TreeIO.width (dictionary certs) ≤ room certs rs :=
    (le_max_left _ _).trans (le_max_right 1 _)
  have one : 1 ≤ room certs rs := le_max_left _ _
  have rounds := Walk.all (p := program) (M := room certs rs) (f := record)
    (g := fun r => [.bit (complete certs r)]) rs (dictionary certs) (fun r h =>
      ⟨rowFee r, row_call certs r, (room_row certs rs r h).2, (room_row certs rs r h).1, ctx, ctx, one⟩)
  rw [mask_eq] at rounds
  exact rounds.exec

abbrev Cap := PrivateArchiveCapMountCm.Tape
abbrev Tape := Cap ⊕ (Walk.Port ⊕ Unit)

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def archiveSlot : Tape := .inl (.inl PrivateArchiveCapMountCm.ledger)
@[expose] def dictionarySlot : Tape := .inr (.inl .ctx)
@[expose] def maskSlot : Tape := .inr (.inl .src)

@[expose] def bank (m : Store Cap Cell) (scan : Store Walk.Port Cell) (reverse : List Cell) : Store Tape Cell
  | .inl i => m i
  | .inr (.inl i) => scan i
  | .inr (.inr _) => reverse

private def scratch : Tape := .inr (.inr ())
private def copyArchive := Block.copy archiveSlot scratch (by nofun)

private def rotateLink : Link Bool Tape where
  toSlot | false => some scratch | true => some maskSlot
  fromSlot | .inr (.inr ()) => some false | .inr (.inl .src) => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_|(i|u)) j h
    · cases h
    · cases i <;> cases h
      rfl
    · cases u
      cases h
      rfl

private def walkLink : Link Walk.Port Tape where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

def block := (copyArchive.seq (rotateLink.subcall PrivateRowChronologyCm.flush)).seq
  (walkLink.subcall (Walk.block program))

@[expose] def input (m : Store Cap Cell) (certs : List Certificate) :=
  bank m (Walk.place [] (dictionary certs) []) []

@[expose] def output (m : Store Cap Cell) (certs : List Certificate) (rs : List Row) :=
  bank m (Walk.place (mask certs rs) (dictionary certs) []) []

def price (rs : List Row) (certs : List Certificate) :=
  3*(batch record rs).length+4+1+((batch record rs).length+1)+1+
    Walk.price program (room certs rs) rs.length

/-- The capped archive and resident dictionary are preserved. The
single-bit replies occupy the mask tape in actual ledger order. -/
theorem exec (m : Store Cap Cell) (certs : List Certificate) (rs : List Row)
    (literalArchive : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rs.map FullPrivateParityCm.augmented)).reverse) :
    block.Exec (input m certs) (output m certs rs) (price rs certs) := by
  let source := batch record rs
  have same : PrivateArchiveCapCm.stream (rs.map FullPrivateParityCm.augmented) = source := by
    simp only [PrivateArchiveCapCm.stream, PrivateArchiveCapCm.encode, source, batch, List.flatMap_map, record]
  have stored : m (.inl PrivateArchiveCapMountCm.ledger) = source.reverse := literalArchive.trans (congrArg List.reverse same)
  let copied := bank m (Walk.place [] (dictionary certs) []) source.reverse
  let ordered := bank m (Walk.place source (dictionary certs) []) []
  have x := Block.copy_exec (m := input m certs) (s := copied)
    archiveSlot scratch (by nofun) (a := source.reverse) stored rfl rfl (by
      rintro (i|(i|u)) h
      · rfl
      · rfl
      · cases u
        exact (h rfl).elim)
  rw [List.length_reverse] at x
  have y := rotateLink.subrun (PrivateRowChronologyCm.flush_exec source []) (m := copied) (s := ordered)
    (by intro i; cases i <;> rfl)
    (by
      intro i
      cases i
      · rfl
      · change source ++ [] = source
        exact List.append_nil source)
    (by
      rintro (_|(i|u)) h
      · rfl
      · cases i <;> first | rfl | cases h
      · cases u
        cases h)
  have z := walkLink.subrun (walked certs rs) (m := ordered) (s := output m certs rs)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|_)) h <;> first | rfl | cases h)
  exact (x.seq y).seq z

theorem mask_tape (m : Store Cap Cell) (certs : List Certificate) (rs : List Row) :
    output m certs rs maskSlot = bits (rs.map (complete certs)) := by rfl

end PrivateCompletionMaskCm

#print axioms PrivateCompletionMaskCm.dictionary_read
#print axioms PrivateCompletionMaskCm.complete_iff
#print axioms PrivateCompletionMaskCm.exec
