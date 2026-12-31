module

public import PrivateRadixBoundaryCm
public import PrivateRadixCompletionCm
public import PrivateCompletionDictionaryCm

public section

/-! Build the sorted Lookup table from actual even boundary
observations and the reached odd prime certificate frames. -/
noncomputable section
namespace PrivateRadixTableCm

open BitTape BitXCode BitYFeasible BitTape.Packing
open SparseSequentialJoin (lookup Ordered)
open PrivateCompletionMaskCm (Certificate covered find)
open PrivateRadixQueriesCm (boundaryKey primeKey keys)
open BitTape.Packing.Walk (cells)

set_option maxRecDepth 30000
set_option maxHeartbeats 850000

@[expose] def primeRow (cert : Certificate) : BitTape.Row := (primeKey cert.1,[false])
@[expose] def boundaryRows (n : ℕ) : List BitTape.Row := (List.range n).map (fun i => (boundaryKey i,[true]))

@[expose] def rawRows (certs : List Certificate) (n : ℕ) := certs.map primeRow ++ boundaryRows n
@[expose] def table (w : ℕ) (certs : List Certificate) (n : ℕ) := radix w (rawRows certs n)

private theorem requestBound (w k : ℕ) (fit : primeKey k < 2^w) : k.size ≤ w := by
  apply Nat.size_le.mpr
  unfold primeKey at fit
  omega

private structure Job where
  w : ℕ
  cert : Certificate
  fit : primeKey cert.1 < 2^w

private def jobInput (r : Job) := PrivateCompletionDictionaryCm.record r.cert
private def jobCtx (r : Job) := num r.w
private def jobOutput (r : Job) := BitTape.input r.w [primeRow r.cert]

private theorem emitFast : Emits jobInput jobCtx Job.w jobOutput jobCtx := by
  let e := fun r : Job => T.pair (jobInput r) (jobCtx r)
  have input : Fast e Job.w (fun r => .pair (num r.cert.1) r.cert.2) := first (q := jobCtx) Fast.input
  have k : Num e Job.w (fun r => r.cert.1) :=
    ⟨Small.scale.mono (fun r => requestBound r.w r.cert.1 r.fit), first input⟩
  have w : Num e Job.w Job.w := Num.of_small Small.scale (second (p := jobInput) Fast.input)
  have p : Num e Job.w (fun r => primeKey r.cert.1) := ((Num.const 2).mul k).add (.const 1)
  have padded := Packing.low_fast p w Small.scale (fun r => r.fit)
  have out := Packing.append (a := fun r : Job => bits (low (primeKey r.cert.1) r.w))
    (b := fun _ => [.mark, .sep, .bit false, .last])
    (by simpa [bits, low] using (Small.scale : Small Job.w Job.w)) padded (Fast.const _)
  apply Fast.pair _ w.fast
  simpa only [jobOutput, BitTape.input, BitTape.block, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    BitTape.stage, primeRow, BitTape.pack, low, high, digits, List.reverse_nil, List.append_assoc,
    bits, List.map_nil, List.map_cons, List.nil_append, List.singleton_append, List.cons_append] using out

@[expose] def room (M : ℕ) := 6*M+10
def certTime (M n : ℕ) := Walk.price emitFast.code (emitFast.fee (room M)) n

private theorem emit_one (r : Job) (M : ℕ) (width : r.w ≤ M) (rowFit : TreeIO.width (jobInput r) ≤ M) :
    Walk.Step emitFast.code (emitFast.fee (room M)) (jobInput r) (jobCtx r) (jobOutput r) (jobCtx r) := by
  apply emitFast.step r
  · unfold room; omega
  · unfold room; omega
  · have h := Genus.width_num r.w
    have b : r.w.size ≤ r.w := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold room jobCtx
    omega
  · have h := Genus.width_num r.w
    have b : r.w.size ≤ r.w := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold room jobCtx
    omega
  · simp only [jobOutput, BitTape.input, BitTape.block, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      BitTape.length_stage, primeRow, List.length_singleton]
    unfold room
    omega

private theorem emit_certs (certs : List Certificate) (w M : ℕ) (width : w ≤ M)
    (fit : ∀ cert ∈ certs, primeKey cert.1 < 2^w ∧ TreeIO.width (PrivateCompletionDictionaryCm.record cert) ≤ M) :
    (Walk.block emitFast.code).Exec
      (Walk.place (PrivateCompletionDictionaryCm.frames certs) (num w) [])
      (Walk.place (BitTape.input w (certs.map primeRow)) (num w) []) (certTime M certs.length) := by
  have ran := Walk.all (p := emitFast.code) (M := emitFast.fee (room M))
    (f := PrivateCompletionDictionaryCm.record) (g := fun c => BitTape.input w [primeRow c])
    certs (num w) (fun c h => emit_one ⟨w,c,(fit c h).1⟩ M width (fit c h).2)
  have same : (certs.flatMap (fun c => BitTape.input w [primeRow c])) = BitTape.input w (certs.map primeRow) := by
    simp only [BitTape.input, BitTape.block, List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [same] at ran
  exact ran.exec

private theorem lookup_absent {V : Type} (xs : List (ℕ × V)) (key : ℕ) :
    lookup key xs = none ↔ ∀ row ∈ xs, row.1 ≠ key := by
  induction xs with
  | nil => simp [lookup]
  | cons a xs ih =>
    rcases a with ⟨k,v⟩
    by_cases e : key = k
    · subst k
      simp [lookup]
    · have ne : k ≠ key := Ne.symm e
      simp [lookup, e, ih, ne]

private theorem marker_mem (n i : ℕ) (hi : i < n) :
    (boundaryKey i, [true]) ∈ boundaryRows n := List.mem_map_of_mem (List.mem_range.mpr hi)

private theorem only_marker (certs : List Certificate) (n i : ℕ) (value : List Bool)
    (present : (boundaryKey i,value) ∈ rawRows certs n) : value = [true] := by
  rcases List.mem_append.mp present with c|b
  · obtain ⟨cert,_,key⟩ := List.mem_map.mp c
    have same := congrArg Prod.fst key
    change 2*cert.1+1 = 2*i at same
    omega
  · obtain ⟨k,_,eq⟩ := List.mem_map.mp b
    exact (congrArg Prod.snd eq).symm

private theorem find_lookup (p : ℕ) (certs : List Certificate) : find p certs = lookup p certs := by
  induction certs with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨k,a⟩
    simp [find, lookup, ih]

private theorem only_prime (certs : List Certificate) (n p : ℕ) (value : List Bool)
    (present : (primeKey p,value) ∈ rawRows certs n) : value = [false] ∧ (find p certs).isSome = true := by
  rcases List.mem_append.mp present with c|b
  · obtain ⟨cert,seen,eq⟩ := List.mem_map.mp c
    have same := congrArg Prod.fst eq
    change 2*cert.1+1 = 2*p+1 at same
    have key : cert.1 = p := by omega
    have certifies : (find p certs).isSome = true := by
      cases hit : find p certs with
      | none =>
        exact ((lookup_absent certs p).mp ((find_lookup p certs).symm.trans hit) cert seen key).elim
      | some _ => rfl
    exact ⟨(congrArg Prod.snd eq).symm, certifies⟩
  · obtain ⟨i,_,eq⟩ := List.mem_map.mp b
    have same := congrArg Prod.fst eq
    change 2*i = 2*p+1 at same
    omega

private theorem find_mem (certs : List Certificate) (k : ℕ) {v : T}
    (hit : find k certs = some v) : (k,v) ∈ certs :=
  Lookup.lookup_mem ((find_lookup k certs).symm.trans hit)

theorem coverage (w : ℕ) (certs : List Certificate) (n : ℕ) :
    PrivateRadixCompletionCm.Coverage (table w certs n) n (covered certs) := by
  let raw := rawRows certs n
  let sorted := table w certs n
  have same : sorted.Perm raw := radix_perm w raw
  constructor
  · intro i hi
    have mem : (boundaryKey i,[true]) ∈ sorted :=
      same.symm.subset (List.mem_append.mpr (.inr (marker_mem n i hi)))
    cases e : lookup (boundaryKey i) sorted with
    | none => exact (False.elim ((lookup_absent sorted _).mp e _ mem rfl))
    | some v =>
      rw [only_marker certs n i v (same.subset (Lookup.lookup_mem e))]
  · intro p
    cases e : lookup (primeKey p) sorted with
    | none =>
      have missing : covered certs p = false := by
        cases hit : find p certs with
        | none => rw [covered, hit]; rfl
        | some v =>
          have present : (primeKey p,[false]) ∈ sorted :=
            same.symm.subset (List.mem_append.mpr (.inl (List.mem_map_of_mem (find_mem certs p hit))))
          exact (False.elim ((lookup_absent sorted _).mp e _ present rfl))
      rw [missing, ite_eq_right (by decide : false ≠ true)]
    | some v =>
      have hit := only_prime certs n p v (same.subset (Lookup.lookup_mem e))
      rw [show covered certs p = true from hit.2, ite_eq_left rfl, hit.1]

theorem widths (w : ℕ) (certs : List Certificate) (n : ℕ)
    (primeFit : ∀ c ∈ certs, primeKey c.1 < 2^w)
    (boundaryFit : ∀ i < n, boundaryKey i < 2^w) :
    Lookup.TableFit w 1 (table w certs n) ∧ Ordered (table w certs n) := by
  have fit : Lookup.TableFit w 1 (rawRows certs n) := by
    intro v hit
    rcases List.mem_append.mp hit with c|b
    · obtain ⟨p, seen, rfl⟩ := List.mem_map.mp c
      exact ⟨primeFit p seen, rfl.le⟩
    · obtain ⟨i, seen, rfl⟩ := List.mem_map.mp b
      exact ⟨boundaryFit i (List.mem_range.mp seen), rfl.le⟩
  exact ⟨fun _ h => fit _ ((radix_perm _ _).subset h), radix_pairwise (fun x h => (fit x h).1)⟩

inductive Extra where
  | observations | copy | reversed | zero | one
  deriving DecidableEq

@[expose] instance : Fintype Extra :=
  ⟨{.observations,.copy,.reversed,.zero,.one}, by intro j; cases j <;> simp⟩

abbrev Tape := Walk.Port ⊕ Extra

@[expose] def bank (cert : Store Walk.Port Cell) (observations copy reverse zero one : List Cell) : Store Tape Cell
  | .inl i => cert i
  | .inr .observations => observations
  | .inr .copy => copy
  | .inr .reversed => reverse
  | .inr .zero => zero
  | .inr .one => one

private def certLink : Link Walk.Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def reverseLink : Link Bool Tape where
  toSlot | false => some (.inl .src) | true => some (.inr .reversed)
  fromSlot | .inl .src => some false | .inr .reversed => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i|j) k h
    · cases i <;> cases h
      rfl
    · cases j <;> cases h
      rfl

private def boundaryLink : Link Bool Tape where
  toSlot | false => some (.inr .copy) | true => some (.inr .reversed)
  fromSlot | .inr .copy => some false | .inr .reversed => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (_|j) k h; cases h; cases j <;> cases h <;> rfl

private def sortLink : Link StableRadix.Stack Tape where
  toSlot | .src => some (.inr .copy) | .zero => some (.inr .zero) | .one => some (.inr .one)
  fromSlot | .inr .copy => some .src | .inr .zero => some .zero | .inr .one => some .one | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (_|j) k h; cases h; cases j <;> cases h <;> rfl

private def recordCerts := certLink.subcall (Walk.block emitFast.code)
private def reverseCerts := reverseLink.subcall PrivateRowChronologyCm.flush
private def copyObservations := Block.copy (Sum.inr Extra.observations : Tape) (.inr .copy) (by nofun)
private def readBoundaries := boundaryLink.subcall PrivateRadixBoundaryCm.block
private def sort := sortLink.call StableRadix.rule .start .done StableRadix.stopped

def block := (((recordCerts.seq reverseCerts).seq copyObservations).seq readBoundaries).seq sort

@[expose] def input (w : ℕ) (certs : List Certificate) (ids : List ℕ) :=
  bank (Walk.place (PrivateCompletionDictionaryCm.frames certs) (num w) []) (Tickets.plain w ids) [] [] [] []

@[expose] def output (w : ℕ) (certs : List Certificate) (ids : List ℕ) (n : ℕ) :=
  bank (Walk.place [] (num w) []) (Tickets.plain w ids) (BitTape.output w (table w certs n)) [] [] []

def price (w M : ℕ) (certs : List Certificate) (ids : List ℕ) (n : ℕ) :=
  let cert := BitTape.input w (certs.map primeRow)
  let boundary := BitTape.input w (boundaryRows n)
  certTime M certs.length + 1 + (cert.length+1) + 1 + (3*(Tickets.plain w ids).length+4) + 1 +
    (PrivateRadixBoundaryCm.price w ids.length + 1 + (boundary.length+cert.length+1)) + 1 +
    (w*(3*(BitTape.input w (rawRows certs n)).length+3)+1)

theorem exec (w M : ℕ) (certs : List Certificate) (ps : List (List ℕ))
    (width : w ≤ M)
    (fit : ∀ cert ∈ certs, primeKey cert.1 < 2^w ∧ TreeIO.width (PrivateCompletionDictionaryCm.record cert) ≤ M)
    (keysFit : ∀ k ∈ keys ps 0, k < 2^w) :
    block.Exec (input w certs (keys ps 0)) (output w certs (keys ps 0) ps.length)
      (price w M certs (keys ps 0) ps.length) := by
  let ids := keys ps 0
  let plain := Tickets.plain w ids
  let cert := BitTape.input w (certs.map primeRow)
  let blank := Walk.place [] (num w) []
  let encoded := bank (Walk.place cert (num w) []) plain [] [] [] []
  let rewound := bank blank plain [] cert.reverse [] []
  let staged := bank blank plain plain cert.reverse [] []
  let beforeSort := bank blank plain (BitTape.input w (rawRows certs ps.length)) [] [] []
  have e := certLink.subrun (emit_certs certs w M width fit) (m := input w certs ids) (s := encoded)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|j) h; cases h; cases j <;> rfl)
  have reversed := PrivateRowChronologyCm.flush_exec cert.reverse []
  rw [List.reverse_reverse, List.length_reverse, List.append_nil] at reversed
  have r := reverseLink.subrun reversed (m := encoded) (s := rewound)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (i|j) h
      · cases i <;> first | rfl | cases h
      · cases j <;> first | rfl | cases h)
  have saved := Block.copy_exec (m := rewound) (s := staged)
    (Sum.inr Extra.observations : Tape) (.inr .copy) (by nofun) (a := plain) rfl rfl rfl (by
      rintro (_|j) h
      · rfl
      · cases j <;> first | rfl | exact (h rfl).elim)
  have read := PrivateRadixBoundaryCm.exec w ids cert.reverse
  have even := PrivateRadixBoundaryCm.boundaries w 0 ps keysFit
  rw [← List.range_eq_range'] at even
  change PrivateRadixBoundaryCm.rows w ids = boundaryRows ps.length at even
  rw [even, List.reverse_reverse, List.length_reverse] at read
  have b := boundaryLink.subrun read (m := staged) (s := beforeSort)
    (by intro i; cases i <;> rfl)
    (by
      intro i
      cases i
      · change cert ++ BitTape.input w (boundaryRows ps.length) =
          BitTape.input w (rawRows certs ps.length)
        simp only [cert, rawRows, BitTape.input, BitTape.block, List.flatMap_append]
      · rfl)
    (by rintro (_|j) h; rfl; cases j <;> first | rfl | cases h)
  have result := sortLink.invoke StableRadix.stopped (StableRadix.runs_sharp w (rawRows certs ps.length))
    (m := beforeSort) (s := output w certs ids ps.length)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (_|j) h; rfl; cases j <;> first | rfl | cases h)
  simpa only [block, recordCerts, reverseCerts, copyObservations, readBoundaries, sort, price, ids,
    cert, plain] using (((e.seq r).seq saved).seq b).seq result

end PrivateRadixTableCm

#print axioms PrivateRadixTableCm.coverage
#print axioms PrivateRadixTableCm.exec
