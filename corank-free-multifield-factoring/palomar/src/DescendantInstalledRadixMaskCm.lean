/- SPDX-License-Identifier: Apache-2.0 -/
module

public import DescendantRadixQueriesCm
public import InstalledPrivateRadixMaskCm
public import Batteries.Tactic.OpenPrivate
import all InstalledPrivateRadixMaskCm
public import PrivateRadixCompletionCm
import all PrivateRadixCompletionCm

public section

/-! Erase a Main row according to its actual first-band descendant
request keys. The existing radix table and row boundaries keep the
numbered row positions, including rows with no requested primes. -/
noncomputable section
namespace DescendantInstalledRadixMaskCm

open BitTape BitXCode BitTape.Packing
open SparseSequentialJoin (attach)
open PrivateRadixQueriesCm (Cap keys boundaryKey)
open PrivateCompletionRegroupCm (groupedReplies decoded)
open PrivateCompletionMaskCm (Certificate covered)
open PrivateRadixCompletionCm (encoded)
open private queriesLink join joinLink regroupLink eraseRequest from PrivateRadixCompletionCm
open private mainLink tables prepareTable lookupTape regroup from InstalledPrivateRadixMaskCm

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

abbrev Tape := InstalledPrivateRadixMaskCm.Tape

@[expose] def observations (certs : List Certificate) (rs : List (List ℕ)) :=
  rs.map (List.map (covered certs))

@[expose] def mask (certs : List Certificate) (rs : List (List ℕ)) :=
  bits (rs.map (List.all · (covered certs)))

@[expose] def input (m : Store Cap Cell) (w : ℕ) (certs : List Certificate) (rs : List (List ℕ)) :=
  InstalledPrivateRadixMaskCm.bank
    (PrivateRadixCompletionCm.bank (DescendantRadixQueriesCm.start m w rs) (Lookup.store [] [] [])
      (PrivateCompletionRegroupCm.input w []))
    (PrivateRadixTableCm.input w certs [])

def output (m : Store Cap Cell) (w last : ℕ) (certs : List Certificate) (rs : List (List ℕ)) :=
  let ids := keys rs 0
  let table := PrivateRadixTableCm.table w certs rs.length
  InstalledPrivateRadixMaskCm.bank
    (PrivateRadixCompletionCm.bank (eraseRequest (DescendantRadixQueriesCm.output m w rs))
      (Lookup.store [] (BitTape.output w table) [])
      (PrivateCompletionRegroupCm.output w last (groupedReplies (observations certs rs) 0)))
    (PrivateRadixTableCm.output w certs ids rs.length)

@[expose] def maskSlot : Tape := InstalledPrivateRadixMaskCm.maskSlot

private def query := mainLink.subcall (queriesLink.subcall DescendantRadixQueriesCm.block)
def block := ((query.seq prepareTable).seq lookupTape).seq regroup

@[expose] def fee (w M : ℕ) (certs : List Certificate) (rs : List (List ℕ)) :=
  let ids := keys rs 0
  let table := PrivateRadixTableCm.table w certs rs.length
  let found := groupedReplies (observations certs rs) 0
  DescendantRadixQueriesCm.fee w rs + 1 + PrivateRadixTableCm.price w M certs ids rs.length + 1 +
    Lookup.price w 1 ids.length table.length + 1 + PrivateCompletionRegroupCm.price w found

theorem mask_exact (certs : List Certificate) (rs : List (List ℕ)) (w : ℕ)
    (bound : (keys rs 0).length ≤ 2^w) :
    bits (decoded w 0 true (groupedReplies (observations certs rs) 0)) = mask certs rs := by
  have fits : 0 + PrivateCompletionRegroupCm.rowSpan (observations certs rs) ≤ 2^w := by
    rw [Nat.zero_add, observations, PrivateRadixCompletionCm.span _ rs 0]
    exact bound
  rw [PrivateCompletionRegroupCm.decoded_groups w _ 0 fits]
  simp [observations, mask, List.map_map, Function.comp_def, List.all_map]

theorem exec {valid : ℕ → T → Prop} (m : Store Cap Cell)
    (rs : List (List ℕ)) (certified : List (PrivateCompletionDictionaryCm.ReachedTag valid)) (w M : ℕ)
    (rowWidth : Survey.largest rs ≤ w) (numericWidth : w ≤ M)
    (keyFit : ∀ k ∈ keys rs 0, k < 2^w) (ticketFit : (keys rs 0).length ≤ 2^w)
    (certFit : ∀ c ∈ PrivateCompletionDictionaryCm.records certified,
      PrivateRadixQueriesCm.primeKey c.1 < 2^w ∧ TreeIO.width (PrivateCompletionDictionaryCm.record c) ≤ M) :
    let certs := PrivateCompletionDictionaryCm.records certified
    ∃ last, block.Exec (input m w certs rs) (output m w last certs rs) (fee w M certs rs) ∧
      output m w last certs rs maskSlot = mask certs rs := by
  intro certs
  let ids := keys rs 0
  let tab := PrivateRadixTableCm.table w certs rs.length
  let ret := groupedReplies (observations certs rs) 0
  let stored := BitTape.output w tab
  let queryDone := DescendantRadixQueriesCm.output m w rs
  let blankTable := PrivateRadixTableCm.input w certs []
  let tableDone := PrivateRadixTableCm.output w certs ids rs.length
  let current := PrivateRadixCompletionCm.bank queryDone (Lookup.store [] [] []) (PrivateCompletionRegroupCm.input w [])
  let ready := PrivateRadixCompletionCm.bank queryDone (Lookup.store [] stored []) (PrivateCompletionRegroupCm.input w [])
  let joined := PrivateRadixCompletionCm.bank (eraseRequest queryDone) (Lookup.store [] stored [])
    (PrivateCompletionRegroupCm.input w ret)
  have queries := queriesLink.subrun (DescendantRadixQueriesCm.exec m w rs rowWidth keyFit)
    (m:=PrivateRadixCompletionCm.bank (DescendantRadixQueriesCm.start m w rs) (Lookup.store [] [] [])
      (PrivateCompletionRegroupCm.input w [])) (s:=current)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|_)) h <;> first | rfl | cases h)
  have a := mainLink.subrun queries (m:=input m w certs rs) (s:=InstalledPrivateRadixMaskCm.bank current blankTable)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|j)) h; cases h; rfl; cases j <;> rfl)
  have built := PrivateRadixTableCm.exec w M certs rs numericWidth certFit keyFit
  have b := tables.subrun built (m:=InstalledPrivateRadixMaskCm.bank current blankTable)
    (s:=InstalledPrivateRadixMaskCm.bank ready tableDone)
    (by rintro (i|j); cases i <;> rfl; cases j <;> rfl)
    (by rintro (i|j); cases i <;> rfl; cases j <;> rfl)
    (by
      rintro ((q|(l|r))|(j|k)) h
      · rfl
      · cases l <;> first | rfl | cases h
      · rfl
      · cases h
      · cases k <;> rfl)
  have boundaryFit (i : ℕ) (hi : i<rs.length) : boundaryKey i < 2^w := by
    have marker : (boundaryKey i,[true]) ∈ PrivateRadixTableCm.boundaryRows rs.length :=
      List.mem_map_of_mem (f := fun j => (boundaryKey j,[true])) (List.mem_range.mpr hi)
    have boundary := PrivateRadixBoundaryCm.boundaries w 0 rs keyFit
    rw [← List.range_eq_range'] at boundary
    change PrivateRadixBoundaryCm.rows w ids = PrivateRadixTableCm.boundaryRows rs.length at boundary
    rw [← boundary] at marker
    obtain ⟨key, seen, eq⟩ := List.mem_map.mp marker
    have actual : key=boundaryKey i := congrArg Prod.fst eq
    rw [← actual]
    exact keyFit key (List.mem_filter.mp seen).1
  have ⟨tableFit, ordered⟩ := PrivateRadixTableCm.widths w certs rs.length (fun x h => (certFit x h).1) boundaryFit
  have merge := Lookup.runs_keys keyFit ticketFit tableFit ordered
  have actual : attach ids.zipIdx tab = encoded ret :=
    PrivateRadixCompletionCm.attach_groups tab rs.length (covered certs)
      (PrivateRadixTableCm.coverage w certs rs.length) rs 0 0 (by omega)
  rw [actual] at merge
  have look := joinLink.invoke Lookup.stopped merge (m:=ready) (s:=joined)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((_ | (p|u)) | (j|r)) h
      · rfl
      · rfl
      · cases u
        cases h
      · rfl
      · cases r <;> first | rfl | cases h)
  have c := mainLink.subrun look (m:=InstalledPrivateRadixMaskCm.bank ready tableDone)
    (s:=InstalledPrivateRadixMaskCm.bank joined tableDone)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|j)) h; cases h; rfl; cases j <;> rfl)
  obtain ⟨last, grouped⟩ := PrivateCompletionRegroupCm.exec w ret
  let final := PrivateRadixCompletionCm.bank (eraseRequest queryDone) (Lookup.store [] stored [])
    (PrivateCompletionRegroupCm.output w last ret)
  have counted := regroupLink.subrun grouped (m:=joined) (s:=final)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|_)) h <;> first | rfl | cases h)
  have d := mainLink.subrun counted (m:=InstalledPrivateRadixMaskCm.bank joined tableDone)
    (s:=output m w last certs rs)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|j)) h; cases h; rfl; cases j <;> rfl)
  exact ⟨last, ((a.seq b).seq c).seq d, mask_exact certs rs w ticketFit⟩

end DescendantInstalledRadixMaskCm

#print axioms DescendantInstalledRadixMaskCm.exec
