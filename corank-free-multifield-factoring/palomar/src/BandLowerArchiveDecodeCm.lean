/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandLowerDependenciesCm

public section

/-! Preserve each materialized archive boundary as a Survey delimiter.
The band merge emits length-free coded records. Before the existing
decoder runs, insert one encoded delimiter at each record boundary. -/
noncomputable section
namespace BandLowerArchiveDecodeCm

open BitTape BitTape.Packing
open TreeIO (tape)
open BandLowerDependenciesCm (Archived)

private def mark (c : Cell) : List Cell :=
  if c = .last then [.bit true, .bit false, .bit false, .last] else [c]

def delimit (xs : List Cell) : List Cell := xs.flatMap mark

private theorem delimit_append (xs ys : List Cell) :
    delimit (xs ++ ys) = delimit xs ++ delimit ys := List.flatMap_append

private theorem delimit_bits (bs : List Bool) : delimit (bits bs) = bits bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change [.bit b] ++ delimit (bits bs) = .bit b :: bits bs
    rw [ih]
    rfl

@[expose] def archives (entries : List (ℕ × Archived)) : List (ℕ × List Cell) :=
  entries.map fun (k, a) => (k, tape a.tree)

@[expose] def segments (entries : List (ℕ × Archived)) : List (ℕ × List Cell) :=
  entries.map fun (k, a) => (k, segment a.tree)

private theorem frame_cons (w k : ℕ) (a : List Cell) (rest : List (ℕ × List Cell)) :
    MaterializedLedgerDecode.frame w ((k, a) :: rest) =
      bits (low k w) ++ [.mark, .sep] ++ bits (MaterializedLedgerDecode.encodePayload a) ++
        [.last] ++ MaterializedLedgerDecode.frame w rest := by
  simp [MaterializedLedgerDecode.frame, BitTape.input, BitTape.block, BitTape.stage,
    BitTape.pack, BitTape.digits, BitTape.high, BitTape.low, bits, List.append_assoc]

theorem delimited (w : ℕ) (entries : List (ℕ × Archived)) :
    delimit (MaterializedLedgerDecode.frame w (archives entries)) =
      MaterializedLedgerDecode.frame w (segments entries) := by
  induction entries with
  | nil => rfl
  | cons p entries ih =>
    obtain ⟨key, a⟩ := p
    change delimit (MaterializedLedgerDecode.frame w ((key, tape a.tree) :: archives entries)) =
      MaterializedLedgerDecode.frame w ((key, segment a.tree) :: segments entries)
    rw [frame_cons, frame_cons]
    simp only [delimit_append, delimit_bits, ih]
    simp [delimit, mark, Packing.segment, MaterializedLedgerDecode.encodePayload,
      MaterializedLedgerDecode.encodeCell, bits, List.append_assoc]

inductive PC where
  | scan | zero1 | zero2 | boundary | rewind | done
  deriving DecidableEq

instance : Fintype PC :=
  ⟨{.scan, .zero1, .zero2, .boundary, .rewind, .done}, by intro q; cases q <;> simp⟩

@[expose] def mem (src rev : List Cell) : Store Bool Cell
  | false => src
  | true => rev

def rule : Rule Bool Cell PC
  | .scan, v =>
    match v false with
    | none => (.rewind, fun _ => .stay)
    | some c => if c = .last then (.zero1, fun p => if p then .push (.bit true) else .pop)
      else (.scan, fun p => if p then .push c else .pop)
  | .zero1, _ => (.zero2, fun p => if p then .push (.bit false) else .stay)
  | .zero2, _ => (.boundary, fun p => if p then .push (.bit false) else .stay)
  | .boundary, _ => (.scan, fun p => if p then .push .last else .stay)
  | .rewind, v =>
    match v true with
    | none => (.done, fun _ => .stay)
    | some c => (.rewind, fun p => if p then .pop else .push c)
  | .done, _ => (.done, fun _ => .stay)

private theorem stopped : Stopped rule .done := fun _ => rfl

private theorem push (c : Cell) (src rev : List Cell) :
    Runs rule .scan (mem (c :: src) rev) .scan (mem src ((mark c).reverse ++ rev)) 4 := by
  by_cases isLast : c = .last
  · subst c
    have one : Runs rule .scan (mem (.last :: src) rev) .zero1 (mem src (.bit true :: rev)) 1 :=
      .one rfl (by intro p; cases p <;> rfl)
    have two : Runs rule .zero1 (mem src (.bit true :: rev)) .zero2
        (mem src (.bit false :: .bit true :: rev)) 1 :=
      .one rfl (by intro p; cases p <;> rfl)
    have three : Runs rule .zero2 (mem src (.bit false :: .bit true :: rev)) .boundary
        (mem src (.bit false :: .bit false :: .bit true :: rev)) 1 :=
      .one rfl (by intro p; cases p <;> rfl)
    have four : Runs rule .boundary (mem src (.bit false :: .bit false :: .bit true :: rev)) .scan
        (mem src (.last :: .bit false :: .bit false :: .bit true :: rev)) 1 :=
      .one rfl (by intro p; cases p <;> rfl)
    exact ((one.trans two).trans three).trans four
  · have one : Runs rule .scan (mem (c :: src) rev) .scan (mem src (c :: rev)) 1 := by
      apply Runs.one
      · simp [rule, peek, mem, isLast]
      · intro p; cases p <;> simp [rule, peek, mem, isLast, Cmd.act]
    simpa [mark, isLast] using one.mono (show 1 ≤ 4 by decide)

private theorem scan (src rev : List Cell) :
    Runs rule .scan (mem src rev) .rewind (mem [] ((delimit src).reverse ++ rev))
      (4 * src.length + 1) := by
  induction src generalizing rev with
  | nil => exact .one rfl (by intro p; cases p <;> rfl)
  | cons c src ih =>
    change Runs rule .scan (mem (c :: src) rev) .rewind
      (mem [] ((mark c ++ delimit src).reverse ++ rev)) (4 * (c :: src).length + 1)
    rw [List.reverse_append, List.append_assoc]
    exact ((push c src rev).trans (ih ((mark c).reverse ++ rev))).mono
      (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega)

private theorem rewind (src rev : List Cell) :
    Runs rule .rewind (mem src rev) .done (mem (rev.reverse ++ src) []) (rev.length + 1) := by
  induction rev generalizing src with
  | nil => exact .one rfl (by intro p; cases p <;> rfl)
  | cons c rev ih =>
    have one : Runs rule .rewind (mem src (c :: rev)) .rewind (mem (c :: src) rev) 1 :=
      .one rfl (by intro p; cases p <;> rfl)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact (one.trans (ih (c :: src))).mono (by omega)

private theorem delimit_length (src : List Cell) : (delimit src).length ≤ 4 * src.length := by
  induction src with
  | nil => simp [delimit]
  | cons c src ih =>
    change (mark c ++ delimit src).length ≤ 4 * (c :: src).length
    have small : (mark c).length ≤ 4 := by by_cases eq : c = .last <;> simp [mark, eq]
    simp only [List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem delimit_run (src : List Cell) :
    Runs rule .scan (mem src []) .done (mem (delimit src) []) (8 * src.length + 2) := by
  have scanRun := scan src []
  rw [List.append_nil] at scanRun
  have pass := rewind [] (delimit src).reverse
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at pass
  have len := delimit_length src
  exact (scanRun.trans pass).mono (by omega)

open BandLowerDependenciesCm in
private def delimitLink : Link Bool Tape where
  toSlot | false => some (.inl (.inl .lower)) | true => some (.inl (.inr ()))
  fromSlot | .inl (.inl .lower) => some false | .inl (.inr _) => some true | _ => none
  forward := by intro i p h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((p | _) | _) i h
    · cases p <;> cases h; rfl
    · cases h; rfl
    · cases h

open BandLowerDependenciesCm in
private def decodeLink : Link MaterializedLedgerDecode.Tape Tape where
  toSlot | .source => some (.inl (.inl .lower)) | .reverse => some (.inl (.inr ()))
         | .output => some (.inl (.inl .requests))
  fromSlot | .inl (.inl .lower) => some .source | .inl (.inr _) => some .reverse
           | .inl (.inl .requests) => some .output | _ => none
  forward := by intro i p h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((p | _) | _) i h
    · cases p <;> cases h <;> rfl
    · cases h; rfl
    · cases h

@[expose] def putLower (band : Store AnchorBandBody.Tape Cell) (lower : List Cell) :
    Store AnchorBandBody.Tape Cell
  | .lower => lower
  | i => band i

def decode :=
  (delimitLink.call rule .scan .done stopped).seq
    (decodeLink.call MaterializedLedgerDecode.rule .start .done MaterializedLedgerDecode.stopped)

private theorem tagged_eq (entries : List (ℕ × Archived)) :
    (segments entries).flatMap Prod.snd = batch Archived.tree (entries.map Prod.snd) := by
  simp [segments, batch, List.flatMap_map]

open BandLowerDependenciesCm in
/-- Read the exact released archive payloads into the Survey input
port. Archive boundaries survive by the explicit delimiter pass. -/
theorem decode_exec (band : Store AnchorBandBody.Tape Cell) (context : List Cell)
    (w : ℕ) (entries : List (ℕ × Archived)) :
    let raw := MaterializedLedgerDecode.frame w (archives entries)
    decode.Exec (bank (putLower band raw) context [] [])
      (bank (putLower band []) context [] (batch Archived.tree (entries.map Prod.snd)))
      (8 * raw.length + 2 + 1 + MaterializedLedgerDecode.steps w (segments entries)) := by
  intro raw
  let start := bank (putLower band raw) context [] []
  let tagged := bank (putLower band (MaterializedLedgerDecode.frame w (segments entries))) context [] []
  let decoded := bank (putLower band []) context [] (batch Archived.tree (entries.map Prod.snd))
  have d := delimit_run raw
  rw [delimited] at d
  have a := delimitLink.invoke stopped d (m := start) (s := tagged)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((p | _) | _) h
      · cases p <;> first | rfl | cases h
      · cases h
      · rfl)
  have run := MaterializedLedgerDecode.run w (segments entries)
  rw [tagged_eq] at run
  have b := decodeLink.invoke MaterializedLedgerDecode.stopped run (m := tagged) (s := decoded)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((p | _) | _) h
      · cases p <;> first | rfl | cases h
      · cases h
      · rfl)
  exact a.seq b

def block := decode.seq BandLowerDependenciesCm.block

open BandLowerDependenciesCm in
/-- The released keyed archive ledger drives the next band's actual
request tape, with no host extraction or precomputed prime lists. -/
theorem release_from_archive (band : Store AnchorBandBody.Tape Cell)
    (oldWidth lower upper limit : ℕ) (entries : List (ℕ × Archived))
    (contextFits : TreeIO.width (bounds lower upper) ≤ limit)
    (countFits : entries.length.size ≤ limit)
    (localFits : ∀ entry ∈ entries, TreeIO.width entry.2.tree ≤ limit ∧
      Survey.wr (entry.2.labels lower upper) ≤ limit ∧ quote lower upper entry.2 ≤ limit) :
    let raw := MaterializedLedgerDecode.frame oldWidth (archives entries)
    let rs := entries.map Prod.snd
    let next := requests lower upper rs
    let w := AnchorBandBody.codeWidth next
    block.Exec
      (bank (putLower band raw) (tape (Survey.state (bounds lower upper) 0 0)) [] [])
      (bank (putLower band []) (tape (info lower upper rs).h) (tape (BitXCode.num w)) (Emit.stream w next 0))
      (8 * raw.length + 2 + 1 + MaterializedLedgerDecode.steps oldWidth (segments entries) + 1 +
        BandLowerDependenciesCm.price lower upper rs limit) := by
  intro raw rs next w
  have a := decode_exec band (tape (Survey.state (bounds lower upper) 0 0)) oldWidth entries
  have b := release (putLower band []) lower upper rs limit contextFits
    (by simpa only [rs, List.length_map] using countFits) (fun a ha => by
      obtain ⟨entry, found, same⟩ := List.mem_map.mp ha
      rw [← same]
      exact localFits entry found)
  exact a.seq b

@[expose] def selected (requests : List (List ℕ)) (archive : ℕ → Archived) : List (ℕ × Archived) :=
  (AnchorBandBody.keys requests).map fun key => (key, archive key)

theorem selected_frame (requests : List (List ℕ)) (table : List BitTape.Row) (archive : ℕ → Archived)
    (found : ∀ key ∈ AnchorBandBody.keys requests, SparseSequentialJoin.lookup key table =
      some (MaterializedLedgerDecode.encodePayload (tape (archive key).tree))) :
    AnchorBandBody.joined requests table =
      MaterializedLedgerDecode.frame (AnchorBandBody.codeWidth requests) (archives (selected requests archive)) := by
  rw [AnchorBandBody.emitted_lower_payloads requests table _ found]
  simp only [MaterializedLedgerDecode.frame, archives, selected, List.map_map, Function.comp_def]

open BandLowerDependenciesCm in
private def bandLink : Link AnchorBandBody.Tape Tape where
  toSlot p := some (.inl (.inl p))
  fromSlot | .inl (.inl p) => some p | _ => none
  forward := by intro p i h; cases h; rfl
  backward := by
    rintro ((p | _) | _) i h
    · cases h; rfl
    · cases h
    · cases h

def cascade := (bandLink.subcall AnchorBandBody.block).seq block

open BandLowerDependenciesCm in
/-- Mount the existing ordered band join directly on the physical
routing chain. The premise identifies the actual selected archive
payload per requested key. It makes no claim that the search found
all of those archives. -/
theorem band_to_next (requested : List (List ℕ)) (witnesses dependencies : List BitTape.Row)
    (ledger : List Cell) (ceiling lower upper limit : ℕ) (archive : ℕ → Archived)
    (witOrder : SparseSequentialJoin.Ordered witnesses)
    (depOrder : SparseSequentialJoin.Ordered dependencies)
    (witFit : ∀ r ∈ witnesses, r.1 < 2 ^ AnchorBandBody.codeWidth requested ∧ r.2.length ≤ ceiling)
    (depFit : ∀ r ∈ dependencies, r.1 < 2 ^ AnchorBandBody.codeWidth requested ∧ r.2.length ≤ ceiling)
    (covered : ∀ key ∈ AnchorBandBody.keys requested, SparseSequentialJoin.lookup key dependencies =
      some (MaterializedLedgerDecode.encodePayload (tape (archive key).tree)))
    (contextFits : TreeIO.width (bounds lower upper) ≤ limit)
    (countFits : (selected requested archive).length.size ≤ limit)
    (localFits : ∀ entry ∈ selected requested archive, TreeIO.width entry.2.tree ≤ limit ∧
      Survey.wr (entry.2.labels lower upper) ≤ limit ∧ quote lower upper entry.2 ≤ limit) :
    let visited := selected requested archive
    let oldWidth := AnchorBandBody.codeWidth requested
    let raw := MaterializedLedgerDecode.frame oldWidth (archives visited)
    let rs := visited.map Prod.snd
    let next := requests lower upper rs
    let w := AnchorBandBody.codeWidth next
    let start := AnchorBandBody.start requested witnesses dependencies ledger
    let finished := AnchorBandBody.done requested witnesses dependencies ledger
    cascade.Exec
      (bank start (tape (Survey.state (bounds lower upper) 0 0)) [] (start .requests))
      (bank (putLower finished []) (tape (info lower upper rs).h) (tape (BitXCode.num w)) (Emit.stream w next 0))
      (AnchorBandBody.price requested witnesses dependencies ceiling + 1 +
        (8 * raw.length + 2 + 1 + MaterializedLedgerDecode.steps oldWidth (segments visited) + 1 +
          BandLowerDependenciesCm.price lower upper rs limit)) := by
  intro visited oldWidth raw rs next w start finished
  let input := bank start (tape (Survey.state (bounds lower upper) 0 0)) [] (start .requests)
  let mounted := bank finished (tape (Survey.state (bounds lower upper) 0 0)) [] []
  have a := bandLink.subrun (AnchorBandBody.band_exec requested witnesses dependencies ledger ceiling
    witOrder depOrder witFit depFit) (m := input) (s := mounted)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((_ | _) | _) h
      · cases h
      · rfl
      · rfl)
  have exactLower : putLower finished raw = finished := by
    funext i
    cases i <;> try rfl
    exact (selected_frame requested dependencies archive covered).symm
  have b : block.Exec
      (bank (putLower finished raw) (tape (Survey.state (bounds lower upper) 0 0)) [] [])
      (bank (putLower finished []) (tape (info lower upper rs).h) (tape (BitXCode.num w)) (Emit.stream w next 0))
      (8 * raw.length + 2 + 1 + MaterializedLedgerDecode.steps oldWidth (segments visited) + 1 +
        BandLowerDependenciesCm.price lower upper rs limit) :=
    release_from_archive finished oldWidth lower upper limit visited contextFits countFits localFits
  rw [exactLower] at b
  exact a.seq b

end BandLowerArchiveDecodeCm

#print axioms BandLowerArchiveDecodeCm.decode_exec
#print axioms BandLowerArchiveDecodeCm.release_from_archive
#print axioms BandLowerArchiveDecodeCm.band_to_next
