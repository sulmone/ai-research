module

public import PrivateCompletionRegroupCm
import all PrivateRadixQueriesCm
import all FullPrivateParityCm

public section

/-! Batch the full-prime completion queries through Brown's two radix
sorts and ordered merge, then restore positive and missing row outcomes. -/
noncomputable section
namespace PrivateRadixCompletionCm

open BitTape BitTape.Packing
open SparseSequentialJoin (attach lookup Ordered)
open PrivateRadixQueriesCm (PrivateRow Cap primes boundaryKey primeKey rowKeys keys)
open PrivateCompletionRegroupCm (rowReplies groupedReplies rowSpan replies decoded)

set_option maxRecDepth 30000
set_option maxHeartbeats 900000

structure Coverage (table : List BitTape.Row) (rowCount : ℕ) (covered : ℕ → Bool) : Prop where
  boundary : ∀ i < rowCount, lookup (boundaryKey i) table = some [true]
  prime : ∀ p, lookup (primeKey p) table = if covered p then some [false] else none

@[expose] def observed (covered : ℕ → Bool) (rs : List PrivateRow) := (rs.map primes).map (List.map covered)

@[expose] def mask (covered : ℕ → Bool) (rs : List PrivateRow) := bits (rs.map (fun r => r.factors.all (fun p => covered p.1)))

@[expose] def encoded (rs : List PrivateCompletionRegroupCm.Reply) : List BitTape.Row :=
  rs.map (fun p => (p.1,[p.2]))

private theorem attach_append (es fs : List Lookup.Request) (table : List BitTape.Row) :
    attach (es++fs) table = attach es table ++ attach fs table := by
  simp only [attach, List.filterMap_append]

private theorem attach_cons (p ticket : ℕ) (tail : List Lookup.Request) (table : List BitTape.Row) :
    attach ((p,ticket)::tail) table =
      match lookup p table with
      | none => attach tail table
      | some value => (ticket,value) :: attach tail table := by
  cases got : lookup p table <;> simp [attach, got]

private theorem attach_row (table : List BitTape.Row) (covered : ℕ → Bool) (ps : List ℕ) (i ticket : ℕ)
    (marker : lookup (boundaryKey i) table = some [true])
    (target : ∀ p, lookup (primeKey p) table = if covered p then some [false] else none) :
    attach ((rowKeys i ps).zipIdx ticket) table = encoded (rowReplies (ps.map covered) ticket) := by
  induction ps generalizing ticket with
  | nil =>
    simp [rowKeys, List.zipIdx_cons, attach, marker, rowReplies, encoded]
  | cons p ps ih =>
    have rest := ih (ticket+1)
    change attach ((primeKey p :: rowKeys i ps).zipIdx ticket) table =
      encoded (rowReplies (covered p :: ps.map covered) ticket)
    rw [List.zipIdx_cons, attach_cons, target p, rowReplies]
    cases covered p <;> simp only [ite_true, ite_false, Bool.false_eq_true, rest, encoded, List.map_cons]

theorem attach_groups (table : List BitTape.Row) (count : ℕ) (covered : ℕ → Bool)
    (valid : Coverage table count covered) (ps : List (List ℕ)) (i ticket : ℕ) (fits : i+ps.length ≤ count) :
    attach ((keys ps i).zipIdx ticket) table = encoded (groupedReplies (ps.map (List.map covered)) ticket) := by
  induction ps generalizing i ticket with
  | nil => rfl
  | cons row rest ih =>
    have head : i < count := by simp only [List.length_cons] at fits; omega
    have tail : i+1+rest.length ≤ count := by simp only [List.length_cons] at fits; omega
    rw [PrivateRadixQueriesCm.keys_cons, List.zipIdx_append, attach_append,
      attach_row table covered row i ticket (valid.boundary i head) valid.prime]
    have lengthKeys : (rowKeys i row).length = row.length+1 := by simp [rowKeys]
    rw [lengthKeys, ih (i+1) (ticket+(row.length+1)) tail]
    simp only [List.map_cons, groupedReplies, List.length_map, encoded, List.map_append]

theorem span (covered : ℕ → Bool) (rs : List (List ℕ)) (i : ℕ) :
    rowSpan (rs.map (List.map covered)) = (keys rs i).length := by
  induction rs generalizing i with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons, PrivateRadixQueriesCm.keys_cons, rowKeys, List.length_append, List.length_map,
      List.length_singleton, rowSpan, List.sum_cons]
    rw [← ih (i+1)]
    rfl

private theorem decoded_mask (w : ℕ) (covered : ℕ → Bool) (rs : List PrivateRow)
    (bound : (keys (rs.map primes) 0).length ≤ 2^w) :
    bits (decoded w 0 true (groupedReplies (observed covered rs) 0)) = mask covered rs := by
  have fits : 0 + rowSpan (observed covered rs) ≤ 2^w := by
    rw [Nat.zero_add, observed, span covered (rs.map primes) 0]
    exact bound
  rw [PrivateCompletionRegroupCm.decoded_groups w _ 0 fits]
  simp only [observed, mask, List.map_map, Function.comp_def, primes, List.all_map, id_eq]

abbrev Tape := PrivateRadixQueriesCm.Tape ⊕ (Lookup.Stack ⊕ PrivateCompletionRegroupCm.Tape)

def bank (queries : Store PrivateRadixQueriesCm.Tape Cell) (join : Store Lookup.Stack Cell)
    (regroup : Store PrivateCompletionRegroupCm.Tape Cell) : Store Tape Cell
  | .inl i => queries i
  | .inr (.inl i) => join i
  | .inr (.inr i) => regroup i

private def queriesLink : Link PrivateRadixQueriesCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def joinLink : Link Lookup.Stack Tape where
  toSlot
    | .edges => some (.inl PrivateRadixQueriesCm.requestSlot)
    | .result => some (.inr (.inr .replies))
    | i => some (.inr (.inl i))
  fromSlot
    | .inl (.inr (.inr ())) => some .edges
    | .inr (.inr .replies) => some .result
    | .inr (.inl .edges) | .inr (.inl .result) => none
    | .inr (.inl i) => some i
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((_ | (_|u)) | (j|r)) i h
    · cases h
    · cases h
    · cases u
      cases h
      rfl
    · cases j <;> cases h <;> rfl
    · cases r <;> cases h
      rfl

private def regroupLink : Link PrivateCompletionRegroupCm.Tape Tape where
  toSlot i := some (.inr (.inr i))
  fromSlot | .inr (.inr i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

private def eraseRequest (m : Store PrivateRadixQueriesCm.Tape Cell) : Store PrivateRadixQueriesCm.Tape Cell
  | .inr (.inr ()) => []
  | i => m i

@[expose] def tableSlot : Tape := .inr (.inl .values)
def maskSlot : Tape := .inr (.inr .output)

private def join := joinLink.call Lookup.rule Lookup.start Lookup.done Lookup.stopped

def block := ((queriesLink.subcall PrivateRadixQueriesCm.block).seq join).seq
  (regroupLink.subcall PrivateCompletionRegroupCm.block)

def input (m : Store Cap Cell) (w : ℕ) (table : List BitTape.Row) :=
  bank (PrivateRadixQueriesCm.start m w) (Lookup.store [] (BitTape.output w table) [])
    (PrivateCompletionRegroupCm.input w [])

def output (m : Store Cap Cell) (w last : ℕ) (table : List BitTape.Row) (rs : List PrivateRow)
    (covered : ℕ → Bool) :=
  bank (eraseRequest (PrivateRadixQueriesCm.output m w rs)) (Lookup.store [] (BitTape.output w table) [])
    (PrivateCompletionRegroupCm.output w last (groupedReplies (observed covered rs) 0))

@[expose] def price (rs : List PrivateRow) (table : List BitTape.Row) (w b M : ℕ) (covered : ℕ → Bool) :=
  PrivateRadixQueriesCm.price rs w M + 1 + Lookup.price w b (keys (rs.map primes) 0).length table.length + 1 +
    PrivateCompletionRegroupCm.price w (groupedReplies (observed covered rs) 0)

theorem exec (m : Store Cap Cell) (rs : List PrivateRow) (table : List BitTape.Row)
    (w b M : ℕ) (covered : ℕ → Bool)
    (stored : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rs.map FullPrivateParityCm.augmented)).reverse)
    (room : 0 < M) (count : rs.length.size ≤ M)
    (fit : ∀ r ∈ rs, BitTape.TreeIO.width (PrivateCompletionMaskCm.record r) ≤ M ∧
      Survey.wr (primes r) ≤ M ∧ PrivateRadixQueriesCm.projectFee r ≤ M)
    (rowWidth : Survey.largest (rs.map primes) ≤ w)
    (keyFit : ∀ c ∈ keys (rs.map primes) 0, c < 2^w)
    (ticketFit : (keys (rs.map primes) 0).length ≤ 2^w)
    (tableFit : Lookup.TableFit w b table) (ordered : Ordered table) (proof : Coverage table rs.length covered) :
    ∃ last, block.Exec (input m w table) (output m w last table rs covered) (price rs table w b M covered) ∧
      output m w last table rs covered maskSlot = mask covered rs := by
  let ids := keys (rs.map primes) 0
  let found := groupedReplies (observed covered rs) 0
  let values := BitTape.output w table
  let requested := PrivateRadixQueriesCm.output m w rs
  let issued := bank requested (Lookup.store [] values []) (PrivateCompletionRegroupCm.input w [])
  let read := bank (eraseRequest requested) (Lookup.store [] values []) (PrivateCompletionRegroupCm.input w found)
  have a := queriesLink.subrun (PrivateRadixQueriesCm.exec m rs w M stored room count fit rowWidth keyFit)
    (m := input m w table) (s := issued) (fun _ => rfl) (fun _ => rfl)
    (by rintro (_|(_|_)) h <;> first | rfl | cases h)
  have merged := Lookup.runs_keys keyFit ticketFit tableFit ordered
  have actual : attach ids.zipIdx table = encoded found := by
    apply attach_groups table rs.length covered proof (rs.map primes) 0 0
    simp
  rw [actual] at merged
  have b := joinLink.invoke Lookup.stopped merged (m := issued) (s := read)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((_ | (_|u)) | (j|r)) h
      · rfl
      · rfl
      · cases u
        cases h
      · rfl
      · cases r <;> first | rfl | cases h)
  obtain ⟨last, grouped⟩ := PrivateCompletionRegroupCm.exec w found
  have c := regroupLink.subrun grouped (m := read) (s := output m w last table rs covered)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|_)) h <;> first | rfl | cases h)
  exact ⟨last, (a.seq b).seq c, decoded_mask w covered rs ticketFit⟩

end PrivateRadixCompletionCm

#print axioms PrivateRadixCompletionCm.attach_groups
#print axioms PrivateRadixCompletionCm.exec
