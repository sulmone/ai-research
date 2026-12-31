/- SPDX-License-Identifier: Apache-2.0 -/
module

public import DescendantExpandedSparseCm
public import BitTapeFairTrial
public import BitTapeFairPrefix
import all BitTapeFairTrial
import all BitTapeFairPrefix

@[expose] public section

/-! Charge the actual descendant sparse answer on its native fair packet.
The mark is selected from the retained prefix. The subsequent solver
packet uses all rows and the ranked columns of the realized ledger. -/
noncomputable section
namespace DescendantSparseProbabilityCm

open BitTape MeasureTheory
open ExpandedLedgerSurveyCm (Record rows)
open SparseSolverField (width)
open SparsePrintedIteration (Pattern)
open BitSparseCost (canonical)
open SparseFiniteSolver (events)
open scoped Classical

set_option maxRecDepth 36000
set_option maxHeartbeats 6700000
set_option synthInstance.maxSize 150000

private theorem word_drop (w : Stream) (dropAt length cursor : ℕ) :
    Packet.wordAt (Fair.drop dropAt w) length cursor=Packet.wordAt w length (dropAt+cursor) := by
  induction length generalizing cursor with
  | zero => rfl
  | succ length ih =>
    change (w (dropAt+cursor),Packet.wordAt (Fair.drop dropAt w) length (cursor+1))=
      (w (dropAt+cursor),Packet.wordAt w length ((dropAt+cursor)+1))
    exact Prod.ext rfl (by simpa only [Nat.add_assoc] using ih (cursor+1))

private theorem vector_drop (w : Stream) (dropAt cursor n k : ℕ) :
    Packet.vecAt (Fair.drop dropAt w) cursor n k=Packet.vecAt w (dropAt+cursor) n k := by
  funext i
  unfold Packet.vecAt
  rw [word_drop,Nat.add_assoc]

private theorem packet_drop (w : Stream) (dropAt cursor j r c k : ℕ) :
    Packet.sample j r c k (Fair.drop dropAt w) cursor=Packet.sample j r c k w (dropAt+cursor) := by
  simp only [Packet.sample,vector_drop,word_drop,Nat.add_assoc]

private theorem solver_drop {R C : Type} [Fintype R] [Fintype C]
    {A : Matrix R C (ZMod 2)} (P : Pattern A) (mark : R) (cursor : ℕ) :
    Fair.drop cursor ⁻¹' Fair.failed (AutoField.seed mark) P mark 0=
      Fair.failed (AutoField.seed mark) P mark cursor := by
  ext w
  simp only [Set.mem_preimage,Fair.failed,Fair.event,Set.mem_ofPred_eq,packet_drop,Nat.add_zero]

/-- Exact raw-packet mass at a fixed feasible mark, derived from the
printed status-cell failure count of the same native solver. -/
theorem fixed_solver {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    {A : Matrix R C (ZMod 2)} (P : Pattern A) (mark : R) (cursor : ℕ)
    (feasible : RetainedPivotMarkCore.Feasible A mark) :
    BitZFair.law.real (Fair.failed (AutoField.seed mark) P mark cursor) ≤ 1/(16*(Fintype.card R:ℝ)) := by
  let seed := AutoField.seed mark
  let size := Law.size (Fintype.card R) (Fintype.card C) (width (Fintype.card R))
  have native := LedgerWiedemannCm.physical_packet_failure P mark 0 feasible
  have flags : (events (fun t : LiteralSparseFair.Raw size=>
        Pipeline.after seed P mark (Law.rawSeeds seed P t) 0 (.inl (.inr .status))=[.bit false])) =
      events (fun t : LiteralSparseFair.Raw size=>(canonical seed P mark (Law.rawSeeds seed P t)).reply=none) := by
    ext t
    simp only [SparseFiniteSolver.mem_events]
    let answer := (canonical seed P mark (Law.rawSeeds seed P t)).reply
    change [Cell.bit answer.isSome]=[.bit false] ↔ answer=none
    cases answer <;> simp
  change (16*Fintype.card R) * (events (fun t : LiteralSparseFair.Raw size=>
    Pipeline.after seed P mark (Law.rawSeeds seed P t) 0 (.inl (.inr .status))=[.bit false])).card ≤ 2^size at native
  rw [flags] at native
  have weighted : (16*(Fintype.card R:ℝ))*BitZFair.law.real (Fair.failed seed P mark cursor)≤1 := by
    rw [Fair.failed_count,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast native
  have count : 0 < (Fintype.card R:ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨mark⟩)
  apply (le_div_iff₀ (by positivity : 0 < 16*(Fintype.card R:ℝ))).mpr
  rw [mul_comm]
  exact weighted

/-- The same fixed-mark debit on the finite public packet used by the
ideal run, before choosing either its native cursor or a later suffix. -/
theorem fixed_solver_uniform {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    {A : Matrix R C (ZMod 2)} (P : Pattern A) (mark : R)
    (feasible : RetainedPivotMarkCore.Feasible A mark) :
    PrivateVirtualUniform.prob (fun t : Law.Input (Fintype.card R) (Fintype.card C) (width (Fintype.card R))=>
      (canonical (AutoField.seed mark) P mark (Law.seeds (AutoField.seed mark) P t)).reply=none) ≤
      1/(16*(Fintype.card R:ℝ)) := by
  let E := fun t : Law.Input (Fintype.card R) (Fintype.card C) (width (Fintype.card R))=>
    (canonical (AutoField.seed mark) P mark (Law.seeds (AutoField.seed mark) P t)).reply=none
  have exactMass : BitZFair.law.real (Fair.failed (AutoField.seed mark) P mark 0)=PrivateVirtualUniform.prob E := by
    change BitZFair.law.real (Fair.event 0 E)=PrivateVirtualUniform.prob E
    simp only [Fair.probability,PrivateVirtualUniform.prob_card,Law.input_card,Nat.zero_add,
      Nat.cast_pow,Nat.cast_ofNat,Law.size,SparseFiniteSolver.events]
  rw [←exactMass]
  exact fixed_solver P mark 0 feasible

abbrev Row (rs : List Record) := Fin (rows rs).length
abbrev Column (rs : List Record) := Fin (LatePublicSparseErasure.keys id (rows rs)).length

def matrix (rs : List Record) : Matrix (Row rs) (Column rs) (ZMod 2) :=
  Pick.Live.matrix (LedgerWiedemannCm.rowMount (rows rs))

def pattern (rs : List Record) : Pattern (matrix rs) :=
  LedgerWiedemannCm.rowPattern (rows rs) (ExpandedLedgerSurveyCm.sortedRows rs)

def chosenMark (rs : List Record) {n : ℕ} (positive : 0<n) (fit : n≤(rows rs).length)
    (b : KalaiExactCoin.Word n.log2) : Row rs := PrivatePrefixSparseCm.mark (pattern rs) positive fit b

def failure (rs : List Record) {n : ℕ} (positive : 0<n) (fit : n≤(rows rs).length) (cursor : ℕ) : Set Stream :=
  {w | DescendantExpandedSparseCm.sparseAnswer rs positive fit w cursor=none}

private theorem at_mark (rs : List Record) {n : ℕ} (positive : 0<n) (fit : n≤(rows rs).length)
    (w : Stream) (cursor : ℕ) (b : KalaiExactCoin.Word n.log2) (picked : Packet.wordAt w n.log2 cursor=b) :
    w∈failure rs positive fit cursor ↔
      w∈Fair.failed (AutoField.seed (chosenMark rs positive fit b)) (pattern rs)
        (chosenMark rs positive fit b) (cursor+n.log2) := by
  have markWord : (DescendantExpandedSparseCm.sparsePacket rs n w cursor).1=b := picked
  have solverBits : (DescendantExpandedSparseCm.sparsePacket rs n w cursor).2=
      (Packet.sample 0 (Fintype.card (Row rs)) (Fintype.card (Column rs))
        (width (Fintype.card (Row rs))) w (cursor+n.log2)).2 := rfl
  change DescendantExpandedSparseCm.sparseAnswer rs positive fit w cursor=none ↔ _
  unfold DescendantExpandedSparseCm.sparseAnswer
  dsimp only
  rw [markWord,solverBits]; rfl

/-- The prefix may include a realized ledger, the cursor, and its actual
mark word. The solver suffix after that word has the exact fixed-mark law. -/
theorem charged_feasible_prefix (rs : List Record) {n : ℕ} (positive : 0<n) (fit : n≤(rows rs).length)
    (cursor : ℕ) (b : KalaiExactCoin.Word n.log2) (H : Set Stream)
    (history : Fair.Determined (cursor+n.log2) H)
    (picked : ∀ w∈H,Packet.wordAt w n.log2 cursor=b)
    (feasible : RetainedPivotMarkCore.Feasible (matrix rs) (chosenMark rs positive fit b)) :
    BitZFair.law.real (H ∩ failure rs positive fit cursor) ≤
      BitZFair.law.real H * (1/(16*((rows rs).length:ℝ))) := by
  let mark := chosenMark rs positive fit b
  let E := Fair.failed (AutoField.seed mark) (pattern rs) mark 0
  have same : H ∩ failure rs positive fit cursor = H ∩ Fair.drop (cursor+n.log2) ⁻¹' E := by
    rw [show Fair.drop (cursor+n.log2) ⁻¹' E=
      Fair.failed (AutoField.seed mark) (pattern rs) mark (cursor+n.log2) from solver_drop _ _ _]
    ext w
    constructor
    · rintro ⟨before,miss⟩
      exact ⟨before,(at_mark rs positive fit w cursor b (picked w before)).mp miss⟩
    · rintro ⟨before,miss⟩
      exact ⟨before,(at_mark rs positive fit w cursor b (picked w before)).mpr miss⟩
  rw [same,history.independent (Fair.measurable_failed (AutoField.seed mark) (pattern rs) mark 0)]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  simpa only [E,Fintype.card_fin] using fixed_solver (pattern rs) mark 0 feasible

/-- At least one realized row suffices for the requested fixed-mark cap. -/
theorem charged_feasible_sixteenth (rs : List Record) {n : ℕ} (positive : 0<n) (fit : n≤(rows rs).length)
    (cursor : ℕ) (b : KalaiExactCoin.Word n.log2) (H : Set Stream)
    (history : Fair.Determined (cursor+n.log2) H)
    (picked : ∀ w∈H,Packet.wordAt w n.log2 cursor=b)
    (feasible : RetainedPivotMarkCore.Feasible (matrix rs) (chosenMark rs positive fit b)) :
    BitZFair.law.real (H ∩ failure rs positive fit cursor)≤BitZFair.law.real H*(1/16:ℝ) := by
  apply (charged_feasible_prefix rs positive fit cursor b H history picked feasible).trans
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  apply one_div_le_one_div_of_le (by norm_num)
  have rows : (1:ℝ)≤(ExpandedLedgerSurveyCm.rows rs).length := by
    exact_mod_cast (show 1≤(ExpandedLedgerSurveyCm.rows rs).length by omega)
  linarith only [rows]

/-- A 32-fold surplus of sampled retained rows pays at most one
sixteenth for an infeasible mark, independently of the solver packet. -/
theorem mark_failure (rs : List Record) {n : ℕ} (positive : 0<n) (fit : n≤(rows rs).length)
    (enough : 32*(LatePublicSparseErasure.keys id (rows rs)).length≤n) :
    PrivateVirtualUniform.prob (fun b=>¬RetainedPivotMarkCore.Feasible (matrix rs) (chosenMark rs positive fit b))≤1/16 := by
  let bad := fun b=>¬RetainedPivotMarkCore.Feasible (matrix rs) (chosenMark rs positive fit b)
  have count : 16*(events bad).card≤2^n.log2 :=
    PrivatePrefixSparseCm.bad_count (pattern rs) positive fit (by simpa only [Fintype.card_fin] using enough)
  change PrivateVirtualUniform.prob bad≤1/16
  rw [PrivateVirtualUniform.prob_card,KalaiExactCoin.word_card,Nat.cast_pow,Nat.cast_ofNat]
  apply (div_le_iff₀ (by positivity)).mpr
  have real : 16*((events bad).card:ℝ)≤(2:ℝ)^n.log2 := by exact_mod_cast count
  change ((events bad).card:ℝ)≤(1/16:ℝ)*(2:ℝ)^n.log2
  linarith only [real]

theorem sparse_allowance {rows : ℕ} (two : 2 ≤ rows) :
    (1/16:ℝ)+1/(16*(rows:ℝ))≤1/10 := by
  have scale : (32:ℝ)≤16*(rows:ℝ) := by exact_mod_cast (show 32≤16*rows by omega)
  have fixed := one_div_le_one_div_of_le (by norm_num : 0<(32:ℝ)) scale
  linarith only [fixed]

private theorem failure_event (rs : List Record) {n : ℕ} (positive : 0<n) (fit : n≤(rows rs).length)
    (cursor w : ℕ) : failure rs positive fit cursor = Fair.event cursor
      (fun t=>PrivatePrefixSparseCm.missed (pattern rs) positive fit w t.1 t.2) := by
  ext fair
  let answer := DescendantExpandedSparseCm.sparseAnswer rs positive fit fair cursor
  change answer=none ↔ [Cell.bit answer.isSome]=[.bit false]
  cases answer <;> simp

private theorem failure_drop (rs : List Record) {n : ℕ} (positive : 0<n) (fit : n≤(rows rs).length)
    (cursor : ℕ) : Fair.drop cursor ⁻¹' failure rs positive fit 0=failure rs positive fit cursor := by
  rw [failure_event rs positive fit 0 0,failure_event rs positive fit cursor 0]
  ext w
  simp only [Set.mem_preimage,Fair.event,Set.mem_ofPred_eq,packet_drop,Nat.add_zero]

/-- With 32 times as many eligible retained rows as ranked columns,
the checked prefix mark count pays infeasibility and the solver packet
jointly. This is a bound on the actual `sparseAnswer`, before any further
quota or deadline exclusions are charged. -/
theorem charged_prefix (rs : List Record) {n : ℕ} (positive : 0<n) (fit : n≤(rows rs).length)
    (two : 2≤(rows rs).length) (cursor : ℕ) (H : Set Stream)
    (history : Fair.Determined cursor H) (enough : 32*(LatePublicSparseErasure.keys id (rows rs)).length≤n) :
    BitZFair.law.real (H ∩ failure rs positive fit cursor)≤BitZFair.law.real H*(1/10:ℝ) := by
  rw [←failure_drop rs positive fit cursor,failure_event rs positive fit 0 0]
  apply PrivatePrefixSparseCm.charged_prefix (pattern rs) positive fit two 0 cursor H history
  simpa only [Fintype.card_fin] using enough

end DescendantSparseProbabilityCm

#print axioms DescendantSparseProbabilityCm.fixed_solver
#print axioms DescendantSparseProbabilityCm.fixed_solver_uniform
#print axioms DescendantSparseProbabilityCm.charged_feasible_prefix
#print axioms DescendantSparseProbabilityCm.charged_feasible_sixteenth
#print axioms DescendantSparseProbabilityCm.mark_failure
#print axioms DescendantSparseProbabilityCm.charged_prefix
