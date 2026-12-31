module

public import BitTapePackDemandOrder
public import IdentityRequestTape
public import AnchorCascadeClosure
public import PhysicalDemandDictionary
import all BitTapePackDemandOrder

public section

namespace AnchorBandBody

open BitTape BitTape.Packing

inductive Tape where
  | requests | count | edges | witnesses | dependencies | newRows | lower | ledger
  deriving DecidableEq

@[expose] instance : Fintype Tape :=
  ⟨{.requests, .count, .edges, .witnesses, .dependencies, .newRows, .lower, .ledger},
    by intro i; cases i <;> simp⟩

@[expose] def bank {A : Type} (requests count edges witnesses dependencies newRows lower ledger : A) : Tape → A
  | .requests => requests
  | .count => count
  | .edges => edges
  | .witnesses => witnesses
  | .dependencies => dependencies
  | .newRows => newRows
  | .lower => lower
  | .ledger => ledger

private def dictionaryLink : Link Once.Port Tape where
  toSlot | .x => some .count | .out => some .requests
  fromSlot | .count => some .x | .requests => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

private def identityLink : Link IdentityRequestTape.Tape Tape where
  toSlot | .source => some .requests | .output => some .edges | _ => none
  fromSlot | .requests => some .source | .edges => some .output | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

private def joinLink (lower : Bool) : Link Merge.Stack Tape where
  toSlot
    | .edges => some .edges
    | .values => some (if lower then .dependencies else .witnesses)
    | .result => some (if lower then .lower else .newRows)
    | _ => none
  fromSlot
    | .edges => some .edges
    | .witnesses => if lower then none else some .values
    | .dependencies => if lower then some .values else none
    | .newRows => if lower then none else some .result
    | .lower => if lower then some .result else none
    | _ => none
  forward := by intro i j h; cases lower <;> cases i <;> cases h <;> rfl
  backward := by intro j i h; cases lower <;> cases j <;> cases h <;> rfl

private def ledgerLink : Link Once.Port Tape where
  toSlot | .x => some .newRows | .out => some .ledger
  fromSlot | .newRows => some .x | .ledger => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

/-- Deduplicate demands, look up each distinct witness and its outgoing
dependencies, and prefix the selected rows to the resident ledger. -/
def block : Block Tape :=
  ((((dictionaryLink.subcall Demand.Dictionary.program).seq
    (identityLink.call IdentityRequestTape.rule .start .done IdentityRequestTape.stopped)).seq
    ((joinLink false).call Merge.rule .start .done Merge.stopped)).seq
    ((joinLink true).call Merge.rule .start .done Merge.stopped)).seq
    (ledgerLink.subcall Wire.Cat.block)

@[expose] def codeWidth (requests : List (List ℕ)) : ℕ := Emit.space requests.length (Survey.largest requests)
@[expose] def keys (requests : List (List ℕ)) : List ℕ :=
  SparseOrderedColumns.ordered id requests.flatten
@[expose] def edges (requests : List (List ℕ)) : List (ℕ × ℕ) := IdentityRequestTape.selfEdges (keys requests)

@[expose] def joined (requests : List (List ℕ)) (table : List Row) : List Cell :=
  input (codeWidth requests) (SparseSequentialJoin.attach (edges requests) table)

@[expose] def start (requests : List (List ℕ)) (witnesses dependencies : List Row) (ledger : List Cell) :=
  let w := codeWidth requests
  bank (Emit.stream w requests 0) (Rank.zeros w) [] (output w witnesses) (output w dependencies) [] [] ledger

@[expose] def done (requests : List (List ℕ)) (witnesses dependencies : List Row) (ledger : List Cell) :=
  let w := codeWidth requests
  bank [] [] (Merge.support w (edges requests)) (output w witnesses) (output w dependencies) []
    (joined requests dependencies) (joined requests witnesses ++ ledger)

@[expose] def price (requests : List (List ℕ)) (witnesses dependencies : List Row) (ceiling : ℕ) : ℕ :=
  let w := codeWidth requests
  let size := (keys requests).length
  Demand.Dictionary.cost w (Emit.pairs requests 0).length +
    (size * (5 * w + 7) + 2) +
    (size + witnesses.length + 1) * (10 * (w + ceiling) + 30) +
    (size + dependencies.length + 1) * (10 * (w + ceiling) + 30) +
    2 * (joined requests witnesses).length + 6

theorem band_exec (requests : List (List ℕ)) (witnesses dependencies : List Row) (ledger : List Cell)
    (ceiling : ℕ)
    (witnessOrder : SparseSequentialJoin.Ordered witnesses)
    (dependencyOrder : SparseSequentialJoin.Ordered dependencies)
    (witnessFit : ∀ r ∈ witnesses, r.1 < 2 ^ codeWidth requests ∧ r.2.length ≤ ceiling)
    (dependencyFit : ∀ r ∈ dependencies, r.1 < 2 ^ codeWidth requests ∧ r.2.length ≤ ceiling) :
    block.Exec (start requests witnesses dependencies ledger) (done requests witnesses dependencies ledger)
      (price requests witnesses dependencies ceiling) := by
  let w := codeWidth requests
  let ks := keys requests
  let es := edges requests
  let copies := Merge.support w es
  let ws := output w witnesses
  let ds := output w dependencies
  let rows := joined requests witnesses
  let below := joined requests dependencies
  have dict := dictionaryLink.subrun (Demand.Dictionary.exec requests)
    (m := start requests witnesses dependencies ledger)
    (s := bank (Rank.labels w ks) [] [] ws ds [] [] ledger)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have index := identityLink.invoke IdentityRequestTape.stopped (IdentityRequestTape.run w ks)
    (m := bank (Rank.labels w ks) [] [] ws ds [] [] ledger)
    (s := bank [] [] copies ws ds [] [] ledger)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have fit : ∀ e ∈ es, e.1 < 2^w := by
    intro e h
    obtain ⟨key, mem, rfl⟩ := List.mem_map.mp h
    exact Demand.Dictionary.keys_fit requests key mem
  have ordered : SparseSequentialJoin.Ordered es := by
    exact ((SparseOrderedColumns.sorted_ordered id requests.flatten).imp Nat.le_of_lt).map
      (fun key => (key, key)) (fun _ _ le => le)
  have materialize := Merge.run (es := es) (xs := witnesses) fit witnessFit
  rw [SparseSequentialJoin.merge_correct _ _ _ ordered witnessOrder le_rfl] at materialize
  have addRows := (joinLink false).invoke Merge.stopped materialize
    (m := bank [] [] copies ws ds [] [] ledger)
    (s := bank [] [] copies ws ds rows [] ledger)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have refs := Merge.run (es := es) (xs := dependencies) fit dependencyFit
  rw [SparseSequentialJoin.merge_correct _ _ _ ordered dependencyOrder le_rfl] at refs
  have lower := (joinLink true).invoke Merge.stopped refs
    (m := bank [] [] copies ws ds rows [] ledger)
    (s := bank [] [] copies ws ds rows below ledger)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have save := ledgerLink.subrun (Wire.Cat.exec rows ledger)
    (m := bank [] [] copies ws ds rows below ledger)
    (s := done requests witnesses dependencies ledger)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have result := ((((dict.seq index).seq addRows).seq lower).seq save)
  refine result.mono ?_
  have size : es.length = ks.length := List.length_map _
  unfold price
  rw [size]
  change _ ≤ Demand.Dictionary.cost w (Emit.pairs requests 0).length +
    (ks.length * (5 * w + 7) + 2) +
    (ks.length + witnesses.length + 1) * (10 * (w + ceiling) + 30) +
    (ks.length + dependencies.length + 1) * (10 * (w + ceiling) + 30) + 2 * rows.length + 6
  have widthEq : w = Emit.space requests.length (Survey.largest requests) := rfl
  rw [widthEq]
  omega

private theorem lookup_exists {key : ℕ} {table : List Row}
    (present : ∃ word, (key, word) ∈ table) : ∃ word, SparseSequentialJoin.lookup key table = some word := by
  induction table with
  | nil => simp at present
  | cons entry rest ih =>
    by_cases same : key = entry.1
    · exact ⟨entry.2, by simp [SparseSequentialJoin.lookup, same]⟩
    · obtain ⟨word, mem⟩ := present
      have tail : (key, word) ∈ rest := by
        rcases List.mem_cons.mp mem with eq | found
        · exact False.elim (same (congrArg Prod.fst eq))
        · exact found
      obtain ⟨word, h⟩ := ih ⟨word, tail⟩
      exact ⟨word, by simpa only [SparseSequentialJoin.lookup, ite_eq_right same] using h⟩

private theorem attach_keys (table : List Row) (ks : List ℕ)
    (covered : ∀ key ∈ ks, ∃ word, (key, word) ∈ table) :
    (SparseSequentialJoin.attach (IdentityRequestTape.selfEdges ks) table).map Prod.fst = ks := by
  induction ks with
  | nil => rfl
  | cons key rest ih =>
    obtain ⟨word, h⟩ := lookup_exists (covered key List.mem_cons_self)
    have tail := ih (fun k hk => covered k (List.mem_cons_of_mem _ hk))
    change ((SparseSequentialJoin.attach ((key, key) :: IdentityRequestTape.selfEdges rest) table).map Prod.fst) = _
    simpa only [SparseSequentialJoin.attach, List.filterMap_cons, h, Option.map_some,
      List.map_cons, List.cons.injEq, true_and] using tail

/-- The witness pass emits exactly one row for every covered request key. -/
theorem materialized_keys (requests : List (List ℕ)) (table : List Row)
    (covered : ∀ key ∈ keys requests, ∃ word, (key, word) ∈ table) :
    let joinedKeys := (SparseSequentialJoin.attach (edges requests) table).map Prod.fst
    joinedKeys = keys requests ∧ joinedKeys.Nodup := by
  have exactKeys := attach_keys table (keys requests) covered
  exact ⟨exactKeys, exactKeys.symm ▸ SparseOrderedColumns.nodup_ordered id requests.flatten⟩


/-- The exact key set written by the witness pass is the fresh part of
the cross-band ledger when the input requests carry that band's keys. -/
theorem materialized_fresh (requests : List (List ℕ)) (table : List Row)
    (tier : ℕ → ℕ) (j : ℕ) (state : AnchorCascadeClosure.Requests ℕ)
    (provided : requests.flatten.toFinset = AnchorCascadeClosure.requestedAt tier j state)
    (covered : ∀ key ∈ keys requests, ∃ word, (key, word) ∈ table) :
    let active := ((SparseSequentialJoin.attach (edges requests) table).map Prod.fst).toFinset
    active = AnchorCascadeClosure.requestedAt tier j state ∧ Disjoint active state.emitted := by
  obtain ⟨written, _⟩ := materialized_keys requests table covered
  have exactDictionary := (PhysicalDemandDictionary.dictionary_paid requests).2.2
  have eq : ((SparseSequentialJoin.attach (edges requests) table).map Prod.fst).toFinset =
      AnchorCascadeClosure.requestedAt tier j state := by
    rw [written, show (keys requests).toFinset = requests.flatten.toFinset from exactDictionary, provided]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact Finset.disjoint_left.mpr (fun _ mem => (Finset.mem_sdiff.mp mem).2)

/-- The dependency pass writes the payload associated with each fresh
request. The payload encoding may carry several lower-band keys. -/
theorem emitted_lower_payloads (requests : List (List ℕ)) (table : List Row)
    (payload : ℕ → List Bool)
    (prepared : ∀ key ∈ keys requests, SparseSequentialJoin.lookup key table = some (payload key)) :
    joined requests table = input (codeWidth requests) ((keys requests).map fun key => (key, payload key)) := by
  apply congrArg (input (codeWidth requests))
  unfold edges
  generalize keys requests = ks at prepared ⊢
  induction ks with
  | nil => rfl
  | cons key rest ih =>
    change SparseSequentialJoin.attach ((key, key) :: IdentityRequestTape.selfEdges rest) table = _
    simp only [SparseSequentialJoin.attach, List.filterMap_cons, prepared key List.mem_cons_self,
      Option.map_some, List.map_cons, List.cons.injEq, true_and]
    exact ih (fun k hk => prepared k (List.mem_cons_of_mem _ hk))

end AnchorBandBody

#print axioms AnchorBandBody.band_exec
#print axioms AnchorBandBody.materialized_keys
#print axioms AnchorBandBody.materialized_fresh
#print axioms AnchorBandBody.emitted_lower_payloads
