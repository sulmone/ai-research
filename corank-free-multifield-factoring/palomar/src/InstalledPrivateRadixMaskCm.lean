module

public import PrivateRadixTableCm
public import Batteries.Tactic.OpenPrivate
public import PrivateRadixCompletionCm
import all PrivateRadixCompletionCm

public section

/-! Install a sorted completion table from the very same observations
that issued the lookup tickets. The archive is read once for queries. -/
noncomputable section
namespace InstalledPrivateRadixMaskCm

open BitTape BitTape.Packing
open SparseSequentialJoin (attach)
open PrivateRadixQueriesCm (PrivateRow Cap primes keys)
open PrivateRadixCompletionCm (observed mask encoded)
open PrivateCompletionRegroupCm (groupedReplies decoded)
open PrivateCompletionMaskCm (Certificate covered)
open private queriesLink join joinLink regroupLink eraseRequest decoded_mask from PrivateRadixCompletionCm

set_option maxRecDepth 31000
set_option maxHeartbeats 850000

abbrev Core := PrivateRadixCompletionCm.Tape
abbrev Table := PrivateRadixTableCm.Tape
abbrev Tape := Core ⊕ Table

@[expose] def bank (m : Store Core Cell) (s : Store Table Cell) : Store Tape Cell
  | .inl i => m i
  | .inr (.inr .observations) => []
  | .inr (.inr .copy) => []
  | .inr i => s i

private def mainLink : Link Core Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def tables : Link Table Tape where
  toSlot
    | .inr .observations => some (.inl (.inl PrivateRadixQueriesCm.plainSlot))
    | .inr .copy => some (.inl PrivateRadixCompletionCm.tableSlot)
    | i => some (.inr i)
  fromSlot
    | .inl (.inl (.inl (.inr (.inl .src)))) => some (.inr .observations)
    | .inl (.inr (.inl .values)) => some (.inr .copy)
    | .inr (.inr .observations) | .inr (.inr .copy) => none
    | .inr i => some i
    | _ => none
  forward := by
    rintro (i|j) k h
    · cases h; rfl
    · cases j <;> cases h <;> rfl
  backward := by
    rintro ((q|(l|r))|(j|k)) i h
    · rcases q with ((x|(p|u))|z)
      · cases h
      · cases p <;> cases h
        rfl
      · cases h
      · cases h
    · cases l <;> cases h
      rfl
    · cases h
    · cases h
      rfl
    · cases k <;> cases h <;> rfl

private def query := mainLink.subcall (queriesLink.subcall PrivateRadixQueriesCm.block)
private def prepareTable := tables.subcall PrivateRadixTableCm.block
private def lookupTape := mainLink.subcall join
private def regroup := mainLink.subcall (regroupLink.subcall PrivateCompletionRegroupCm.block)

def block := ((query.seq prepareTable).seq lookupTape).seq regroup

@[expose] def input (m : Store Cap Cell) (w : ℕ) (certs : List Certificate) :=
  bank (PrivateRadixCompletionCm.input m w []) (PrivateRadixTableCm.input w certs [])

@[expose] def output (m : Store Cap Cell) (w last : ℕ) (certs : List Certificate) (rs : List PrivateRow) :=
  let ids := keys (rs.map primes) 0
  bank (PrivateRadixCompletionCm.output m w last (PrivateRadixTableCm.table w certs rs.length) rs (covered certs))
    (PrivateRadixTableCm.output w certs ids rs.length)

@[expose] def maskSlot : Tape := .inl PrivateRadixCompletionCm.maskSlot

@[expose] def exactPrice (w M : ℕ) (certs : List Certificate) (rs : List PrivateRow) :=
  let ids := keys (rs.map primes) 0
  let table := PrivateRadixTableCm.table w certs rs.length
  let found := groupedReplies (observed (covered certs) rs) 0
  PrivateRadixQueriesCm.price rs w M + 1 + PrivateRadixTableCm.price w M certs ids rs.length + 1 +
    Lookup.price w 1 ids.length table.length + 1 + PrivateCompletionRegroupCm.price w found

@[expose] def bound (w M : ℕ) (certs : List Certificate) (rs : List PrivateRow) :=
  let n := rs.length
  let q := (keys (rs.map primes) 0).length
  PrivateRadixQueriesCm.price rs w M + PrivateRadixTableCm.price w M certs (keys (rs.map primes) 0) n +
    50*(q+(certs.length+n)+1)*(w+3)^2 + q*(3*w+6) + n + 6

theorem price_le (w M : ℕ) (certs : List Certificate) (rs : List PrivateRow)
    (fit : (keys (rs.map primes) 0).length ≤ 2^w) :
    exactPrice w M certs rs ≤ bound w M certs rs := by
  let ids := keys (rs.map primes) 0
  let t := PrivateRadixTableCm.table w certs rs.length
  let found := groupedReplies (observed (covered certs) rs) 0
  have tLen : t.length = certs.length+rs.length := by
    simp [t, PrivateRadixTableCm.table, PrivateRadixTableCm.rawRows, PrivateRadixTableCm.boundaryRows,
      length_radix]
  have exactReplies : attach ids.zipIdx t = encoded found := by
    apply PrivateRadixCompletionCm.attach_groups t rs.length (covered certs)
      (PrivateRadixTableCm.coverage w certs rs.length) (rs.map primes) 0 0
    simp
  have replies := Lookup.attach_length ids.zipIdx t
  rw [exactReplies, List.length_zipIdx] at replies
  have hits : found.length ≤ ids.length := by simpa only [encoded, List.length_map] using replies
  have spanFit : 0 + PrivateCompletionRegroupCm.rowSpan (observed (covered certs) rs) ≤ 2^w := by
    rw [Nat.zero_add, observed, PrivateRadixCompletionCm.span (covered certs) (rs.map primes) 0]
    exact fit
  have decodedLen : (decoded w 0 true found).length = rs.length := by
    rw [show found = groupedReplies (observed (covered certs) rs) 0 from rfl,
      PrivateCompletionRegroupCm.decoded_groups w _ 0 spanFit]
    simp [observed]
  have scan := Nat.mul_le_mul_right (3*w+6) hits
  have lookup := Lookup.price_le w 1 ids.length t.length
  rw [tLen] at lookup
  change PrivateRadixQueriesCm.price rs w M + 1 + PrivateRadixTableCm.price w M certs ids rs.length + 1 +
    Lookup.price w 1 ids.length t.length + 1 + PrivateCompletionRegroupCm.price w found ≤ _
  unfold bound PrivateCompletionRegroupCm.price
  rw [tLen, decodedLen]
  change _ ≤ PrivateRadixQueriesCm.price rs w M + PrivateRadixTableCm.price w M certs ids rs.length +
    50*(ids.length+(certs.length+rs.length)+1)*(w+3)^2 + ids.length*(3*w+6) + rs.length + 6
  have qwidth : w + 1 + 2 = w + 3 := by omega
  rw [qwidth] at lookup
  omega

theorem exec {valid : ℕ → BitXCode.T → Prop} (m : Store Cap Cell)
    (rs : List PrivateRow) (certified : List (PrivateCompletionDictionaryCm.ReachedTag valid)) (w M : ℕ)
    (stored : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rs.map FullPrivateParityCm.augmented)).reverse)
    (room : 0 < M) (count : rs.length.size ≤ M)
    (fit : ∀ r ∈ rs, TreeIO.width (PrivateCompletionMaskCm.record r) ≤ M ∧
      Survey.wr (primes r) ≤ M ∧ PrivateRadixQueriesCm.projectFee r ≤ M)
    (rowWidth : Survey.largest (rs.map primes) ≤ w) (numericWidth : w ≤ M)
    (keyFit : ∀ c ∈ keys (rs.map primes) 0, c < 2^w)
    (ticketFit : (keys (rs.map primes) 0).length ≤ 2^w)
    (certFit : ∀ c ∈ PrivateCompletionDictionaryCm.records certified,
      PrivateRadixQueriesCm.primeKey c.1 < 2^w ∧ TreeIO.width (PrivateCompletionDictionaryCm.record c) ≤ M) :
    let certs := PrivateCompletionDictionaryCm.records certified
    ∃ last, block.Exec (input m w certs) (output m w last certs rs) (bound w M certs rs) ∧
      output m w last certs rs maskSlot = mask (covered certs) rs := by
  intro certs
  let ids := keys (rs.map primes) 0
  let tab := PrivateRadixTableCm.table w certs rs.length
  let ret := groupedReplies (observed (covered certs) rs) 0
  let value := BitTape.output w tab
  let queryDone := PrivateRadixQueriesCm.output m w rs
  let blankTable := PrivateRadixTableCm.input w certs []
  let tableDone := PrivateRadixTableCm.output w certs ids rs.length
  let current := PrivateRadixCompletionCm.bank queryDone (Lookup.store [] [] []) (PrivateCompletionRegroupCm.input w [])
  let ready := PrivateRadixCompletionCm.bank queryDone (Lookup.store [] value []) (PrivateCompletionRegroupCm.input w [])
  let joined := PrivateRadixCompletionCm.bank (eraseRequest queryDone) (Lookup.store [] value [])
    (PrivateCompletionRegroupCm.input w ret)
  have queries := queriesLink.subrun (PrivateRadixQueriesCm.exec m rs w M stored room count fit rowWidth keyFit)
    (m := PrivateRadixCompletionCm.input m w []) (s := current)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|_)) h <;> first | rfl | cases h)
  have a := mainLink.subrun queries (m := input m w certs) (s := bank current blankTable)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|(_|j)) h
      · cases h
      · rfl
      · cases j <;> rfl)
  have built := PrivateRadixTableCm.exec w M certs (rs.map primes) numericWidth certFit keyFit
  rw [List.length_map] at built
  have b := tables.subrun built (m := bank current blankTable) (s := bank ready tableDone)
    (by rintro (i|j); cases i <;> rfl; cases j <;> rfl)
    (by rintro (i|j); cases i <;> rfl; cases j <;> rfl)
    (by
      rintro ((q|(l|r))|(j|k)) h
      · rfl
      · cases l <;> first | rfl | cases h
      · rfl
      · cases h
      · cases k <;> rfl)
  have boundaryFit (i : ℕ) (hi : i < rs.length) : PrivateRadixQueriesCm.boundaryKey i < 2^w := by
    have marker : (PrivateRadixQueriesCm.boundaryKey i,[true]) ∈ PrivateRadixTableCm.boundaryRows rs.length :=
      List.mem_map_of_mem (f := fun j => (PrivateRadixQueriesCm.boundaryKey j,[true])) (List.mem_range.mpr hi)
    have boundary := PrivateRadixBoundaryCm.boundaries w 0 (rs.map primes) keyFit
    rw [← List.range_eq_range', List.length_map] at boundary
    change PrivateRadixBoundaryCm.rows w ids = PrivateRadixTableCm.boundaryRows rs.length at boundary
    rw [← boundary] at marker
    obtain ⟨key, seen, eq⟩ := List.mem_map.mp marker
    have actual := congrArg Prod.fst eq
    change key = PrivateRadixQueriesCm.boundaryKey i at actual
    rw [← actual]
    exact keyFit key (List.mem_filter.mp seen).1
  have ⟨tableFit, ordered⟩ := PrivateRadixTableCm.widths w certs rs.length (fun x h => (certFit x h).1) boundaryFit
  have merge := Lookup.runs_keys keyFit ticketFit tableFit ordered
  have actual : attach ids.zipIdx tab = encoded ret := by
    apply PrivateRadixCompletionCm.attach_groups tab rs.length (covered certs)
      (PrivateRadixTableCm.coverage w certs rs.length) (rs.map primes) 0 0
    simp
  rw [actual] at merge
  have look := joinLink.invoke Lookup.stopped merge (m := ready) (s := joined)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((_ | (p|u)) | (j|r)) h
      · rfl
      · rfl
      · cases u
        cases h
      · rfl
      · cases r <;> first | rfl | cases h)
  have c := mainLink.subrun look (m := bank ready tableDone) (s := bank joined tableDone)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|(_|j)) h
      · cases h
      · rfl
      · cases j <;> rfl)
  obtain ⟨last, regrouped⟩ := PrivateCompletionRegroupCm.exec w ret
  let final := PrivateRadixCompletionCm.output m w last tab rs (covered certs)
  have counted := regroupLink.subrun regrouped (m := joined) (s := final)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|_)) h <;> first | rfl | cases h)
  have d := mainLink.subrun counted (m := bank joined tableDone) (s := output m w last certs rs)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|(_|j)) h
      · cases h
      · rfl
      · cases j <;> rfl)
  have all : block.Exec (input m w certs) (output m w last certs rs) (exactPrice w M certs rs) :=
    (((a.seq b).seq c).seq d)
  exact ⟨last, all.mono (price_le w M certs rs ticketFit), decoded_mask w (covered certs) rs ticketFit⟩

end InstalledPrivateRadixMaskCm

#print axioms InstalledPrivateRadixMaskCm.price_le
#print axioms InstalledPrivateRadixMaskCm.exec
