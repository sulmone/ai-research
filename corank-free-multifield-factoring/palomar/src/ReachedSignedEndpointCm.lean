module

public import ReachedSignedEvaluatorCm
public import Wave3GCRTParityMatrix
public import Wave3GCRTParityRow
public import Wave3GCRTTerminalParity
public import Wave3GCRTRecordProduct

@[expose] public section

/-! The corrected signed evaluator and materialized matrix address the
same rational keys. A validated dependency gives even exponents and the
ordered product gives the matching endpoint norm square. -/
noncomputable section
namespace ReachedSignedEndpointCm

open BitTape Finset PrintedPublicMatrixLayout
open ReachedSignedEvaluatorCm (Source entries picked signed outcome)
open FifthSignedSourceWord (RationalKey)
open MainInternalChildLoop (Outcome)
open SparseSequentialProducts (coordinates)
open Wave3GCRTParityLabels (rational code)
open LiteralPublicFieldRoot (evaluate)
open scoped Classical BigOperators

set_option maxRecDepth 28000
set_option maxHeartbeats 5000000

private theorem chosenMap {X Y : Type} (f : X → Y) (rs : List X) (reply : Pick.Answer) :
    SelectedRationalRootsCm.chosen (rs.map f) reply = (SelectedRationalRootsCm.chosen rs reply).map f := by
  change Pick.chosen (rs.map f) (reply.getD []) = (Pick.chosen rs (reply.getD [])).map f
  generalize reply.getD [] = marks
  induction rs generalizing marks with
  | nil => rfl
  | cons x xs ih =>
    cases marks with
    | nil => rfl
    | cons a marks =>
      by_cases h : a.2 = 1 <;> simp [Pick.chosen, h] at ih ⊢
      all_goals rw [ih]

theorem entries_eq (rs : List Source) (reply : Pick.Answer) :
    SelectedRationalRootsCm.selectedEntries (rs.map entries) reply = signed (picked rs reply) := by
  rw [SelectedRationalRootsCm.selectedEntries, chosenMap]
  rfl

theorem evaluator_value {N k : ℕ} (budget : ℕ) (F : NativeMixedLedger.Family N k)
    (rs : List Source) (reply : Pick.Answer) :
    (outcome budget F (picked rs reply)).1 =
      SelectedRationalRootsCm.publicOutcome budget F.keyResidue (rs.map entries) reply := by
  unfold outcome SelectedRationalRootsCm.publicOutcome
  rw [entries_eq]

/-- Archive rows read the divided report. The sign and the occurrence
correction use the distinct positive codes emitted by Lane 3. -/
theorem archive_exact (r : Wave3GCRTParityRow.Request) (key : RationalKey)
    (only : ∀ e ∈ r.other, Wave3GCRTParityLabels.isAlgebraic e.1) :
    code (rational key) ∈ Wave3GCRTParityRow.codes r ↔
      (exponentVector (entries (.archive r.archive)) key : ZMod 2) ≠ 0 :=
  Wave3GCRTParityRow.rational_code_mem r key only

/-- The terminal emitter carries the signed exponent parity across every
atom of the same stamped word. -/
theorem terminal_exact (r : Wave3GCRTTerminalParity.Request) (key : RationalKey)
    (only : ∀ e ∈ r.other, Wave3GCRTParityLabels.isAlgebraic e.1) :
    code (rational key) ∈ Wave3GCRTTerminalParity.codes r ↔
      (exponentVector (entries (.terminal r.occurrence r.word)) key : ZMod 2) ≠ 0 := by
  unfold Wave3GCRTTerminalParity.codes
  rw [List.mem_map]
  have names : (∃ c ∈ Wave3GCRTTerminalParity.flags r, code c = code (rational key)) ↔
      rational key ∈ Wave3GCRTTerminalParity.flags r := by
    constructor
    · rintro ⟨c,h,eq⟩
      exact (Wave3GCRTParityLabels.code_injective eq) ▸ h
    · intro h
      exact ⟨_,h,rfl⟩
  rw [names, Wave3GCRTTerminalParity.flags, SparseParityRuns.mem_flags _ Wave3GCRTParityLabels.code_injective,
    Wave3GCRTTerminalParity.entries, Wave3GCRTParityLabels.weight_append,
    Wave3GCRTParityLabels.other_weight_zero key r.other only, add_zero, Wave3GCRTTerminalParity.rational_weight_exact]
  rfl

private theorem chosenIndices {n : ℕ} (dep : Fin n → ZMod 2) :
    Pick.chosen (List.finRange n) (coordinates dep) = (List.finRange n).filter (fun i => decide (dep i=1)) := by
  have zipped : (List.finRange n).zip (coordinates dep) = (List.finRange n).map fun i => (i,(i.val,dep i)) := by
    apply List.ext_getElem
    · simp [coordinates]
    · intro i _ _; simp [coordinates]
  rw [Pick.chosen,zipped,List.filterMap_map]
  have same (ls : List (Fin n)) :
      ls.filterMap (fun i => if dep i=1 then some i else none) = ls.filter (fun i => decide (dep i=1)) := by
    induction ls with
    | nil => rfl
    | cons i tail ih => by_cases h : dep i=1 <;> simp [h,ih]
  exact same _

def aligned {n : ℕ} (src : Fin n → Source) : List Source := (List.finRange n).map src

private theorem picked_exact {n : ℕ} (src : Fin n → Source) (dep : Fin n → ZMod 2) :
    picked (aligned src) (some (coordinates dep)) = ((List.finRange n).filter (fun i => decide (dep i=1))).map src := by
  rw [picked,aligned,chosenMap]
  exact congrArg (List.map src) (chosenIndices dep)

private theorem exponents (rs : List Source) (key : RationalKey) :
    exponentVector (signed rs) key = (rs.map (fun r => exponentVector (entries r) key)).sum := by
  simp only [exponentCoordinate, signed, FifthRationalLedger.exponent]
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

/-- The actual canonical reply is the same list used by the signed
selector. Its corrected rational exponent vector has even entries. -/
theorem selected_even (table : List (List ℕ)) (src : Fin table.length → Source)
    (dep : Fin table.length → ZMod 2)
    (kernel : (PrivateLedgerColumnCm.matrix table).transpose.mulVec dep = 0)
    (rowExact : ∀ i key, code (rational key) ∈ table.get i ↔
      (exponentVector (entries (src i)) key : ZMod 2) ≠ 0)
    (key : RationalKey) : Even (exponentVector (signed (picked (aligned src) (some (coordinates dep)))) key) := by
  let chosen := Finset.univ.filter (fun i => dep i=1)
  let e := fun i => exponentVector (entries (src i)) key
  have indicator : (fun i => if i ∈ chosen then (1:ZMod 2) else 0) = dep := by
    funext i
    rcases BitYSparseCode.bits_cases (dep i) with off | on
    · simp [chosen,off]
    · simp [chosen,on]
  have parity := Wave3GCRTParityMatrix.kernel_even table key e (fun i => rowExact i key) chosen (by rwa [indicator])
  rw [picked_exact,exponents,List.map_map]
  change Even (((List.finRange table.length).filter (fun i => decide (dep i=1))).map e).sum
  have noDup := (List.nodup_finRange table.length).filter (fun i => decide (dep i=1))
  rw [← List.sum_toFinset _ noDup]
  have same : ((List.finRange table.length).filter (fun i => decide (dep i=1))).toFinset = chosen := by
    ext i
    simp [chosen]
  rw [same]
  exact parity

variable {N k : ℕ} [NeZero N]

omit [NeZero N] in
private theorem row_units (val : RationalKey → (ZMod N)ˣ) (rs : List Source) :
    (entriesValue (G := (ZMod N)ˣ) val (signed rs) : ZMod N) = (rs.map (fun r => (entriesValue (G := (ZMod N)ˣ) val (entries r) : ZMod N))).prod := by
  induction rs with
  | nil => simp [signed,entriesValue]
  | cons r rs ih =>
    simp only [signed,List.flatMap_cons,entriesValue,List.map_append,List.prod_append,Units.val_mul,
      List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]

/-- The reconstructed endpoint squares to the product of the selected
row norms once their actual field atoms and unit residues are identified. -/
theorem norm_square {F : Type} (family : NativeMixedLedger.Family N k) (val : RationalKey → (ZMod N)ˣ)
    (budget : ℕ) (table : List (List ℕ)) (src : Fin table.length → Source)
    (dep : Fin table.length → ZMod 2)
    (kernel : (PrivateLedgerColumnCm.matrix table).transpose.mulVec dep = 0)
    (rowExact : ∀ i key, code (rational key) ∈ table.get i ↔
      (exponentVector (entries (src i)) key : ZMod 2) ≠ 0)
    (a z : ZMod N) (ps : List (MultiFieldFoldCm.Packet N)) (fields : List F)
    (alg : Source → F → ZMod N) (norm : Source → ZMod N)
    (unit : ∀ e ∈ signed (picked (aligned src) (some (coordinates dep))),
      family.keyResidue e.1 = (val e.1 : ZMod N))
    (reached : (outcome budget family (picked (aligned src) (some (coordinates dep)))).1 = .row a)
    (reconstructed : MultiFieldFoldCm.outcome budget ps a = .row z)
    (fieldValues : (ps.map (fun p => (p.factors.map (evaluate p.root)).prod *
      (evaluate p.root p.denominator)⁻¹^2)).prod =
      (fields.map (fun j => ((picked (aligned src) (some (coordinates dep))).map (fun r => alg r j)).prod)).prod)
    (rowValues : ∀ r ∈ picked (aligned src) (some (coordinates dep)),
      (entriesValue (G := (ZMod N)ˣ) val (entries r) : ZMod N) * (fields.map (alg r)).prod = norm r) :
    z^2 = ((picked (aligned src) (some (coordinates dep))).map norm).prod := by
  let reply : Pick.Answer := some (coordinates dep)
  let selected := picked (aligned src) reply
  let exponents := exponentVector (signed selected)
  let base := exponents.support
  have p : ∀ key, Even (exponentVector (SelectedRationalRootsCm.selectedEntries ((aligned src).map entries) reply) key) := by
    intro key
    rw [entries_eq]
    exact selected_even table src dep kernel rowExact key
  have seen := (evaluator_value budget family (aligned src) reply).symm.trans reached
  have use := Wave3GCRTRecoveredSquare.rational_square budget family.keyResidue val ((aligned src).map entries)
    reply a base (by simpa only [entries_eq] using unit) p (by rw [entries_eq]) seen
  rw [entries_eq] at use
  change a^2 = ((exponents.prod fun key e => val key ^ e : (ZMod N)ˣ) : ZMod N) at use
  rw [show exponents = exponentVector (signed selected) from rfl, aggregateValue, row_units] at use
  exact Wave3GCRTRecordProduct.reached_endpoint_norm_square budget ps selected fields
    (fun r => (entriesValue (G := (ZMod N)ˣ) val (entries r) : ZMod N)) alg a z norm reconstructed use fieldValues rowValues

end ReachedSignedEndpointCm

#print axioms ReachedSignedEndpointCm.archive_exact
#print axioms ReachedSignedEndpointCm.terminal_exact
#print axioms ReachedSignedEndpointCm.selected_even
#print axioms ReachedSignedEndpointCm.norm_square
