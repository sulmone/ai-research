/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedRationalResultCm
public import BitTapeModMount
public import BitTapeRadix
public import BitTapeOrder
public import BitTapePackWalk
public import BitTapePackFast
public import PrivateRowChronologyCm
public import BitPublicRationalPrice
public import BitYReconstructGuard
public import BitYReconstructSignedPower
public import BitYReconstructKeyResidue
public import BitYReconstructArith
public import BitYReconstructTests
public import BitYPreCutoff
public import BitYPrePrimitives
public import BitYPreResidue
public import Batteries.Tactic.OpenPrivate
import all BitTapeModMount
import all BitTapeRadix
import all BitTapeOrder
import all BitTapePackWalk
import all BitTapePackFast
import all BitPublicRationalPrice
import all BitYReconstructGuard
import all BitYReconstructSignedPower
import all BitYReconstructKeyResidue
import all BitYReconstructArith
import all BitYReconstructTests
import all BitYPreCutoff
import all BitYPrePrimitives
import all BitYPreResidue
public import ReachedSignedEvaluatorCm
public import PrivateMixedRationalRunCm
import all PrivateMixedRationalRunCm
public import ReachedRationalPortCm
import all ReachedRationalPortCm
import all PrivateMixedRationalViewCm
import all ExpandedRadixRecoveryCm

public section

/-! Preserve the complete report register state for the physical
decoder, then run the signed rational recovery via a streaming BitTape
pipeline (unpack -> flatten+measure -> key-residue+radix-emit ->
StableRadix sort -> strip -> streaming combine+fold -> report) so the
work rate stays at `Rate (b + 3 * η)` instead of `Rate (3 * b)`! -/
noncomputable section
namespace PrivateMixedRationalTailCm

open BitTape BitXCode BitTape.Packing BitTape.Packing.Walk BitTape.Mod
open BitYCost BitYPre BitYReconstruct BitYBackend Filter
open MainInternalChildLoop (Outcome)
open NativeMixedLedger (Family)
open LiteralPublicRational (Entry code combine sorted grouped)
open FifthSignedSourceWord (RationalKey)
open BitPublicRationalReserve (exponentMass)
open BitPublicBackendClock (keyWidths rationalRun)
open PrivateMixedRationalRunCm (View Evaluate waiting)
open ReachedSignedEvaluatorCm (arithmeticBank metadata)
open PrivateMixedRationalRunCm (answerAt)
open PrivateMixedRationalRunCm (statusAt)
open private dataAt picking copyAnswer copyStatus link from PrivateMixedRationalRunCm
open scoped Classical

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 100000

/-! ### Section 1. Legacy `reached_pair` & Public API Types (100% Upstream-Compatible) -/

section Report

open PrivateMixedRationalRunCm (Tape bank block)

local instance : DecidableEq Tape := Classical.decEq _

theorem reached_pair {N k C : ℕ} (w budget W M K L B : ℕ) (F : Family N k) (f : T)
    (state : Store View Cell) (rs : List PostPeelSignedArchiveCm.SignedRow) (reply : Pick.Answer)
    (view : state PrivateMixedRationalViewCm.pickerAt = ReachedSignedRationalArchiveCm.payload rs)
    (answer : state PrivateMixedRationalViewCm.answerAt = Validate.binary w reply)
    (status : state PrivateMixedRationalViewCm.statusAt = [.bit reply.isSome])
    (big : 1 < N) (ready : BitYFlag.Ready F f C) (positive : 1 ≤ M)
    (fits : ∀ r ∈ ReachedSignedEvaluatorCm.picked (ReachedSignedRationalArchiveCm.rows rs) reply,
      ReachedSignedEvaluatorCm.shape M r ∧ (ReachedSignedEvaluatorCm.entries r).length ≤ L ∧
        ReachedSignedEvaluatorCm.rowCost M r ≤ K)
    (keys : keyWidths (ReachedSignedEvaluatorCm.signed
      (ReachedSignedEvaluatorCm.picked (ReachedSignedRationalArchiveCm.rows rs) reply)) ≤ W)
    (mass : (exponentMass (ReachedSignedEvaluatorCm.signed
      (ReachedSignedEvaluatorCm.picked (ReachedSignedRationalArchiveCm.rows rs) reply))).size ≤ W)
    (debit : (ReachedSignedEvaluatorCm.outcome budget F
      (ReachedSignedEvaluatorCm.picked (ReachedSignedRationalArchiveCm.rows rs) reply)).2.size ≤ B) :
    let y := ReachedSignedEvaluatorCm.outcome budget F
      (ReachedSignedEvaluatorCm.picked (ReachedSignedRationalArchiveCm.rows rs) reply)
    ∃ out spent, block.Exec (waiting state (ReachedSignedEvaluatorCm.header budget N k f)) out spent ∧
      (∀ p : Pair.Port, out (.inr (.inr (.inl p))) = TreeIO.state (ReachedRationalPortCm.report y.1 y.2) true p) ∧
      ∀ p, out (.inl p) = state p := by
  intro y
  let words := ReachedSignedEvaluatorCm.view (ReachedSignedRationalArchiveCm.rows rs)
  let a := Validate.binary w reply
  let flag := [Cell.bit reply.isSome]
  let head := ReachedSignedEvaluatorCm.header budget N k f
  let base (x z : List Cell) := bank state (SelectedRationalRootsCm.bank (picking x z)
    (arithmeticBank (TreeIO.state .nil true) [] head))
  have saved := Block.copy_exec (.inl PrivateMixedRationalViewCm.answerAt : Tape) answerAt (by nofun)
    (m := waiting state head) (s := base a []) answer rfl rfl (by
      rintro (_|((_|i)|_)) off
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · rfl)
  have flagged := Block.copy_exec (.inl PrivateMixedRationalViewCm.statusAt : Tape) statusAt (by nofun)
    (m := base a []) (s := base a flag) status rfl rfl (by
      rintro (_|((_|i)|_)) off
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · rfl)
  let result := SelectedRationalRootsCm.bank (SelectedRationalRootsCm.drained (LedgerSelectedRowsCm.output words reply))
    (arithmeticBank (TreeIO.state (ReachedRationalPortCm.report y.1 y.2) true) [] [])
  let out := bank state (fun p => if p = dataAt then [] else result p)
  have source := ReachedSignedEvaluatorCm.exec w budget W M K L B F f big ready
    (ReachedSignedRationalArchiveCm.rows rs) reply positive fits keys mass debit
  have used := link.subrun source (m := base a flag) (s := out)
    (by
      rintro ((_|i)|(p|b))
      · rfl
      · cases i <;> first | rfl | exact view.symm
      · cases p <;> rfl
      · cases b <;> rfl)
    (by
      rintro ((_|i)|(p|b))
      · rfl
      · cases i <;> first | rfl | exact view.symm
      · cases p <;> rfl
      · cases b <;> rfl)
    (by
      rintro (_|((_|i)|_)) off
      · rfl
      · cases off
      · cases i <;> first | rfl | cases off
      · cases off)
  exact ⟨out, _, (saved.seq flagged).seq used, (by intro p; cases p <;> rfl), fun _ => rfl⟩

end Report

open PostPeelSignedArchiveCm (SignedRow)

abbrev Live := PrivateMixedRationalViewCm.Live
abbrev Tape := PrivateMixedRationalResultCm.Tape
abbrev Run := PrivateMixedRationalRunCm.Tape

@[expose] def livePort (i : Live) : Tape := .inl (.inl (.inl i))

structure Caps where
  budget : ℕ
  width : ℕ
  atomWidth : ℕ
  rowWork : ℕ
  rowLength : ℕ
  ticks : ℕ

@[expose] def picked (rs : List SignedRow) (reply : Pick.Answer) :=
  ReachedSignedEvaluatorCm.picked (ReachedSignedRationalArchiveCm.rows rs) reply

@[expose] def eval {N k : ℕ} (p : Caps) (F : Family N k) (rs : List SignedRow) (reply : Pick.Answer) :=
  ReachedSignedEvaluatorCm.outcome p.budget F (picked rs reply)

structure Fit {N k : ℕ} (p : Caps) (F : Family N k) (rs : List SignedRow) (reply : Pick.Answer) : Prop where
  positive : 1 ≤ p.atomWidth
  rows : ∀ r ∈ picked rs reply, ReachedSignedEvaluatorCm.shape p.atomWidth r ∧
    (ReachedSignedEvaluatorCm.entries r).length ≤ p.rowLength ∧
    ReachedSignedEvaluatorCm.rowCost p.atomWidth r ≤ p.rowWork
  keys : keyWidths (ReachedSignedEvaluatorCm.signed (picked rs reply)) ≤ p.width
  mass : (exponentMass (ReachedSignedEvaluatorCm.signed (picked rs reply))).size ≤ p.width
  ticks : (eval p F rs reply).2.size ≤ p.ticks

private def viewWire : Link View Tape where
  toSlot i := some (.inl (.inl i))
  fromSlot | .inl (.inl i) => some i | _ => none
  forward := by intro _ _ h; cases h; rfl
  backward := by rintro ((_|_)|_) _ h; cases h; rfl; cases h; cases h

@[expose] def start (N k : ℕ) (p : Caps) (f : T) (live : Store Live Cell) : Store Tape Cell :=
  PrivateMixedRationalResultCm.bank
    (waiting (PrivateMixedRationalViewCm.start live) (ReachedSignedEvaluatorCm.header p.budget N k f))
    (Compact.bin N)

/-! ### Section 2. Explicit Width Helpers, `writes_cells`, & Linear `key_residue_linear` -/

private theorem width_bits (bs : List Bool) :
    TreeIO.width (T.bits bs) ≤ 4 * bs.length + 1 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb : TreeIO.width (T.bit b) ≤ 3 := by cases b <;> decide
    simp only [T.bits, List.foldr_cons, TreeIO.pair_width, List.length_cons]
    change TreeIO.width (T.bit b) + TreeIO.width (T.bits bs) + 1 ≤ _
    omega

private theorem width_num (n : ℕ) : TreeIO.width (num n) ≤ 4 * n.size + 1 := by
  simpa only [num, BitXHeap.encode_length] using width_bits (BitXHeap.encode n.size n)

private theorem width_integer (z : ℤ) : TreeIO.width (integer z) ≤ 4 * z.natAbs.size + 5 := by
  cases z with
  | ofNat n =>
    have h := width_num n
    have hb : TreeIO.width (T.bit false) ≤ 3 := by decide
    simp only [integer, TreeIO.pair_width]
    change TreeIO.width (T.bit false) + TreeIO.width (num n) + 1 ≤ 4 * n.size + 5
    omega
  | negSucc n =>
    have h := width_num n
    have hsz : n.size ≤ (n + 1).size := Nat.size_le_size (Nat.le_succ n)
    have hb : TreeIO.width (T.bit true) ≤ 3 := by decide
    simp only [integer, Int.natAbs_negSucc, Nat.succ_eq_add_one, TreeIO.pair_width]
    omega

private theorem width_residue {N : ℕ} (pos : 0 < N) (a : ZMod N) :
    TreeIO.width (residue N a) ≤ 4 * N.size + 1 := by
  rw [BitYPre.residue_pos pos]
  let _ : NeZero N := ⟨pos.ne'⟩
  have hlt : a.val.size ≤ N.size := Nat.size_le_size (ZMod.val_lt a).le
  have h := width_num a.val
  omega

private theorem size_le_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem ite_true_eq {c : Prop} [Decidable c] {α : Sort*} (a b : α) (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_false_eq {c : Prop} [Decidable c] {α : Sort*} (a b : α) (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem width_keyTree (key : RationalKey) :
    TreeIO.width (keyTree key) ≤ 4 * (code key).size + 12 := by
  cases key with
  | sign => decide
  | prime p =>
    have hp := width_num p
    have hsz : p.size ≤ (code (.prime p)).size :=
      Nat.size_le_size (Nat.right_le_pair 1 p)
    have ht : TreeIO.width (T.tag 1) ≤ 7 := by decide
    simp only [keyTree, TreeIO.pair_width]
    omega
  | denominator j =>
    have hj := width_num j
    have hsz : j.size ≤ (code (.denominator j)).size :=
      Nat.size_le_size (Nat.right_le_pair 2 j)
    have ht : TreeIO.width (T.tag 2) ≤ 9 := by decide
    simp only [keyTree, TreeIO.pair_width]
    omega

private theorem width_entryTree (e : Entry) :
    TreeIO.width (entryTree e) ≤ 8 * (code e.1).size + 4 * e.2.natAbs.size + 25 := by
  have hc := width_num (code e.1)
  have hk := width_keyTree e.1
  have he := width_integer e.2
  simp only [entryTree, TreeIO.pair_width]
  omega

private theorem width_outcomeTree {N : ℕ} (pos : 0 < N) (y : Outcome N (ZMod N)) :
    TreeIO.width (BitYReconstruct.outcomeTree (residue N) y) ≤ 4 * N.size + 20 := by
  cases y with
  | failed =>
    have h : TreeIO.width (BitYReconstruct.outcomeTree (residue N) (.failed : Outcome N (ZMod N))) ≤ 20 := by
      simp only [BitYReconstruct.outcomeTree, TreeIO.pair_width]; decide
    omega
  | row z =>
    have hz := width_residue pos z
    have ht : TreeIO.width (T.tag 1) ≤ 7 := by decide
    have hn : TreeIO.width T.nil = 1 := TreeIO.nil_width
    simp only [BitYReconstruct.outcomeTree, TreeIO.pair_width]
    omega
  | factor d safe =>
    have hd := width_num d
    have hlt : d.size ≤ N.size := Nat.size_le_size safe.2.1.le
    have ht : TreeIO.width (T.tag 2) ≤ 9 := by decide
    have hn : TreeIO.width T.nil = 1 := TreeIO.nil_width
    simp only [BitYReconstruct.outcomeTree, TreeIO.pair_width]
    omega

private theorem writes_cells (x : T) (tail : List Cell) (e : T) :
    Within TreeIO.write (TreeIO.frame TreeIO.write (.pair x (cells tail)) e)
      (cells (TreeIO.tape x ++ tail)) (40 * TreeIO.width x) := by
  induction x generalizing tail with
  | nil =>
    have a : Within (.fst .arg) (TreeIO.frame TreeIO.write (.pair .nil (cells tail)) e) .nil 3 :=
      Within.arg.left
    exact (Within.no a (Within.mk Within.literal Within.arg.right)).mono (by rw [TreeIO.nil_width]; decide)
  | pair x y ix iy =>
    let s := TreeIO.frame TreeIO.write (.pair (.pair x y) (cells tail)) e
    have a : Within (.fst .arg) s (.pair x y) 3 := Within.arg.left
    have h := Within.app Within.self (Within.mk a.right Within.arg.right) (iy tail)
    have b := Within.app (Within.self (x := T.pair (.pair x y) (cells tail)) (f := T.pair TreeIO.write e))
      (Within.mk a.left h) (ix (TreeIO.tape y ++ tail))
    have hEq : T.pair (.bit false) (cells (TreeIO.tape x ++ (TreeIO.tape y ++ tail))) =
        cells (TreeIO.tape (.pair x y) ++ tail) := by
      simp [TreeIO.tape, TreeIO.word, bits, cells, glyph, List.append_assoc]
    rw [← hEq, TreeIO.pair_width]
    exact (Within.yes a (Within.mk Within.literal b)).mono (by omega)

/-- Linear-in-`C` cost bound for `BitYReconstruct.keyResidueCode` (avoids squaring `C`). -/
private def keyPriceLinear (nBits kBits C keyBits : ℕ) : ℕ :=
  (C + keyBits + 2) * (159 * nBits + 192) + residueBasicCost nBits +
    kBits + C + 54 * keyBits + 280

private theorem key_residue_linear {n k C i j l m : ℕ} {family : Family n k}
    {f ρ N K F P : T} {key : RationalKey}
    (pos : 0 < n) (hf : BitYFlag.Ready family f C)
    (hn : Within N ρ (num n) i) (hk : Within K ρ (num k) j)
    (hx : Within F ρ f l) (hp : Within P ρ (keyTree key) m) :
    Within (keyResidueCode N K F P) ρ (residue n (family.keyResidue key))
      (i + j + l + m + keyPriceLinear n.size k.size C (code key).size) := by
  have hRes : ∀ e : T, Within Key.resolve (.pair (Key.frame n k f key) e)
      (residue n (family.keyResidue key))
      ((C + (code key).size + 2) * (159 * n.size + 192) + residueBasicCost n.size +
        k.size + C + 54 * (code key).size + 220) := by
    intro e
    have arg := Within.arg (x := Key.frame n k f key) (f := e)
    have hn' : Within Key.base (.pair (Key.frame n k f key) e) (num n) 4 := arg.left.left
    have hDivBound : ∀ a : ℕ, a.size ≤ C + (code key).size + 2 →
        BitYArithmetic.divCost a n ≤ (C + (code key).size + 2) * (159 * n.size + 192) := by
      intro a ha
      unfold BitYArithmetic.divCost
      have hmin : min a.size n.size ≤ n.size := min_le_right _ _
      exact Nat.mul_le_mul ha (by omega)
    cases key with
    | sign =>
      have one := residue_cast_counted (a := 1) pos hn' Within.literal
      rw [Nat.cast_one] at one
      have s := mod_neg_counted pos hn' one
      have hcap := hDivBound 1 ((by decide : (1 : ℕ).size ≤ 1).trans (by omega))
      exact (Within.no arg.right.left s).mono (by omega)
    | prime p =>
      have hb : p.size ≤ (code (.prime p)).size :=
        Nat.size_le_size (Nat.right_le_pair 1 p)
      have hcap := hDivBound p (by omega)
      have casted := residue_cast_counted (a := p) pos hn' arg.right.right
      exact (Within.yes arg.right.left (Within.no arg.right.left.right casted)).mono (by omega)
    | denominator d =>
      have hb : d.size ≤ (code (.denominator d)).size :=
        Nat.size_le_size (Nat.right_le_pair 2 d)
      obtain ⟨v, hwidth⟩ := Key.denominator_run (d := d) hf arg.left.right.left arg.left.right.right arg.right.right
      have hcap := hDivBound (family.denominator d) (by omega)
      have casted := residue_cast_counted pos hn' v
      exact (Within.yes arg.right.left (Within.yes arg.right.left.right casted)).mono (by omega)
  exact (Within.app .lam (Within.mk (Within.mk hn (Within.mk hk hx)) hp) (hRes _)).mono
    (by unfold keyPriceLinear; omega)

/-! ### Section 3. Deterministic Stream Transformers (`unpackBlock` & `stripRadixBlock`) -/

private inductive DecodeTape where
  | source | reverse | out
  deriving DecidableEq

private instance : Fintype DecodeTape :=
  ⟨{.source, .reverse, .out}, by intro i; cases i <;> simp⟩

private def decBank {α : Type} (s r o : α) : DecodeTape → α
  | .source => s
  | .reverse => r
  | .out => o

private inductive UnpackPC where
  | start | header
  | read (drop : Bool)
  | next (drop : Bool) (a : Bool)
  | last (drop : Bool) (a b : Bool)
  | rewind | done | bad
  deriving DecidableEq

private instance : Fintype UnpackPC where
  elems := {.start, .header, .read false, .read true,
    .next false false, .next false true, .next true false, .next true true,
    .last false false false, .last false false true, .last false true false, .last false true true,
    .last true false false, .last true false true, .last true true false, .last true true true,
    .rewind, .done, .bad}
  complete i := by
    cases i with
    | read d => cases d <;> simp
    | next d a => cases d <;> cases a <;> simp
    | last d a b => cases d <;> cases a <;> cases b <;> simp
    | _ => simp

private def unpackRule : Rule DecodeTape Cell UnpackPC
  | .start, v => (if (v .source).isNone then .rewind else .header, fun _ => .stay)
  | .header, v =>
    match v .source with
    | some .sep => (.read true, decBank .pop .stay .stay)
    | some _ => (.header, decBank .pop .stay .stay)
    | none => (.bad, fun _ => .stay)
  | .read d, v =>
    match v .source with
    | some .last => (.start, decBank .pop (.push .last) .stay)
    | some (.bit a) => (.next d a, decBank .pop .stay .stay)
    | _ => (.bad, fun _ => .stay)
  | .next d a, v =>
    match v .source with
    | some (.bit b) => (.last d a b, decBank .pop .stay .stay)
    | _ => (.bad, fun _ => .stay)
  | .last d a b, v =>
    match v .source with
    | some (.bit c) =>
      match MaterializedLedgerDecode.decodeCell a b c with
      | some cell =>
        (.read false, decBank .pop (if d then .stay else .push cell) .stay)
      | none => (.bad, fun _ => .stay)
    | _ => (.bad, fun _ => .stay)
  | .rewind, v =>
    match v .reverse with
    | none => (.done, fun _ => .stay)
    | some c => (.rewind, decBank .stay .pop (.push c))
  | .done, _ => (.done, fun _ => .stay)
  | .bad, _ => (.bad, fun _ => .stay)

private theorem unpack_stopped : Stopped unpackRule .done := fun _ => rfl

private def unpackBlock : Block DecodeTape :=
  (Sweep.identity DecodeTape).call unpackRule .start .done unpack_stopped

private theorem unpack_cell (d : Bool) (cell : Cell) (rest rev : List Cell) :
    Runs unpackRule (.read d)
      (decBank (bits (MaterializedLedgerDecode.encodeCell cell) ++ rest) rev [])
      (.read false) (decBank rest (if d then rev else cell :: rev) []) 3 := by
  have step3 : ∀ a b c : Bool, MaterializedLedgerDecode.decodeCell a b c = some cell →
      Runs unpackRule (.read d)
        (decBank (.bit a :: .bit b :: .bit c :: rest) rev [])
        (.read false) (decBank rest (if d then rev else cell :: rev) []) 3 := by
    intro a b c hdec
    have s1 : Runs unpackRule (.read d) (decBank (.bit a :: .bit b :: .bit c :: rest) rev [])
        (.next d a) (decBank (.bit b :: .bit c :: rest) rev []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have s2 : Runs unpackRule (.next d a) (decBank (.bit b :: .bit c :: rest) rev [])
        (.last d a b) (decBank (.bit c :: rest) rev []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have s3 : Runs unpackRule (.last d a b) (decBank (.bit c :: rest) rev [])
        (.read false) (decBank rest (if d then rev else cell :: rev) []) 1 := by
      apply Runs.one
      · simp [unpackRule, peek, decBank, hdec]
      · intro i; cases i <;> cases d <;> simp [unpackRule, peek, decBank, hdec, Cmd.act]
    exact (s1.trans s2).trans s3
  cases cell with
  | bit b =>
    cases b
    · exact step3 false false false rfl
    · exact step3 false false true rfl
  | mark => exact step3 false true false rfl
  | sep => exact step3 false true true rfl
  | last => exact step3 true false false rfl

private theorem unpack_cells (cs rest rev : List Cell) :
    Runs unpackRule (.read false)
      (decBank (bits (MaterializedLedgerDecode.encodePayload cs) ++ rest) rev [])
      (.read false) (decBank rest (cs.reverse ++ rev) []) (3 * cs.length) := by
  induction cs generalizing rev with
  | nil =>
    simpa only [MaterializedLedgerDecode.encodePayload, List.flatMap_nil, bits, List.map_nil,
      List.nil_append, List.reverse_nil, List.length_nil, Nat.mul_zero] using Runs.refl _ _
  | cons c cs ih =>
    have h1 := unpack_cell false c (bits (MaterializedLedgerDecode.encodePayload cs) ++ rest) rev
    have h2 := ih (c :: rev)
    simp only [MaterializedLedgerDecode.encodePayload, List.flatMap_cons, bits, List.map_append,
      List.append_assoc, List.reverse_cons, List.length_cons] at h1 h2 ⊢
    exact (h1.trans h2).mono (by omega)

private theorem unpack_rewind (rev out : List Cell) :
    Runs unpackRule .rewind (decBank [] rev out) .done (decBank [] [] (rev.reverse ++ out))
      (rev.length + 1) := by
  induction rev generalizing out with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c rev ih =>
    have h1 : Runs unpackRule .rewind (decBank [] (c :: rev) out) .rewind (decBank [] rev (c :: out)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h1.trans (ih (c :: out))

private def unpackPrice (rs : List ReachedSignedEvaluatorCm.Source) : ℕ :=
  (rs.map fun r => 4 * TreeIO.width (ReachedSignedEvaluatorCm.tree r) + 8).sum + 2

private theorem unpack_exec (rs : List ReachedSignedEvaluatorCm.Source) :
    unpackBlock.Exec
      (decBank (LedgerSelectedRowsCm.framed (rs.map ReachedSignedEvaluatorCm.fragment)) [] [])
      (decBank [] [] (batch ReachedSignedEvaluatorCm.tree rs))
      (unpackPrice rs) := by
  have hAux : ∀ (ls : List ReachedSignedEvaluatorCm.Source) (rev : List Cell),
      Runs unpackRule .start
        (decBank (LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment)) rev [])
        .done (decBank [] [] (rev.reverse ++ batch ReachedSignedEvaluatorCm.tree ls))
        (unpackPrice ls + rev.length) := by
    intro ls
    induction ls with
    | nil =>
      intro rev
      have h1 : Runs unpackRule .start (decBank [] rev []) .rewind (decBank [] rev []) 1 :=
        Runs.one rfl (by intro i; cases i <;> rfl)
      have h2 := unpack_rewind rev []
      simp only [List.map_nil, LedgerSelectedRowsCm.framed, MaterializedLedgerDecode.frame,
        BitTape.input, BitTape.block, List.flatMap_nil, batch, List.append_nil] at h2 ⊢
      exact (h1.trans h2).mono (by unfold unpackPrice; simp; omega)
    | cons r ls ih =>
      intro rev
      let t := ReachedSignedEvaluatorCm.tree r
      have hFrame : LedgerSelectedRowsCm.framed ((r :: ls).map ReachedSignedEvaluatorCm.fragment) =
          .mark :: .sep :: (bits (MaterializedLedgerDecode.encodePayload (Cell.bit false :: TreeIO.tape t)) ++
            .last :: LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment)) := by
        simp only [List.map_cons, LedgerSelectedRowsCm.framed, MaterializedLedgerDecode.frame,
          BitTape.input, BitTape.block, BitTape.stage, BitTape.pack, BitTape.high, BitTape.low,
          BitTape.digits, bits, List.map_cons, List.map_nil, List.flatMap_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.append_assoc, ReachedSignedEvaluatorCm.fragment, t]
      rw [hFrame]
      have s1 : Runs unpackRule .start
          (decBank (.mark :: .sep :: (bits (MaterializedLedgerDecode.encodePayload (.bit false :: TreeIO.tape t)) ++
            .last :: LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment))) rev [])
          .header
          (decBank (.mark :: .sep :: (bits (MaterializedLedgerDecode.encodePayload (.bit false :: TreeIO.tape t)) ++
            .last :: LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment))) rev []) 1 :=
        Runs.one rfl (by intro i; cases i <;> rfl)
      have s2 : Runs unpackRule .header
          (decBank (.mark :: .sep :: (bits (MaterializedLedgerDecode.encodePayload (.bit false :: TreeIO.tape t)) ++
            .last :: LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment))) rev [])
          .header
          (decBank (.sep :: (bits (MaterializedLedgerDecode.encodePayload (.bit false :: TreeIO.tape t)) ++
            .last :: LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment))) rev []) 1 :=
        Runs.one rfl (by intro i; cases i <;> rfl)
      have s3 : Runs unpackRule .header
          (decBank (.sep :: (bits (MaterializedLedgerDecode.encodePayload (.bit false :: TreeIO.tape t)) ++
            .last :: LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment))) rev [])
          (.read true)
          (decBank (bits (MaterializedLedgerDecode.encodePayload (.bit false :: TreeIO.tape t)) ++
            .last :: LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment)) rev []) 1 :=
        Runs.one rfl (by intro i; cases i <;> rfl)
      have hSplit : bits (MaterializedLedgerDecode.encodePayload (.bit false :: TreeIO.tape t)) ++
            .last :: LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment) =
          bits (MaterializedLedgerDecode.encodeCell (.bit false)) ++
            (bits (MaterializedLedgerDecode.encodePayload (TreeIO.tape t)) ++
              .last :: LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment)) := by
        simp [MaterializedLedgerDecode.encodePayload, bits, List.append_assoc]
      have s4 := unpack_cell true (.bit false)
        (bits (MaterializedLedgerDecode.encodePayload (TreeIO.tape t)) ++
          .last :: LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment)) rev
      rw [← hSplit] at s4
      have s5 := unpack_cells (TreeIO.tape t)
        (.last :: LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment)) rev
      have s6 : Runs unpackRule (.read false)
          (decBank (.last :: LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment))
            ((TreeIO.tape t).reverse ++ rev) [])
          .start
          (decBank (LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment))
            (.last :: (TreeIO.tape t).reverse ++ rev) []) 1 :=
        Runs.one rfl (by intro i; cases i <;> rfl)
      have s7 := ih (.last :: (TreeIO.tape t).reverse ++ rev)
      have hOut : (.last :: (TreeIO.tape t).reverse ++ rev).reverse ++ batch ReachedSignedEvaluatorCm.tree ls =
          rev.reverse ++ batch ReachedSignedEvaluatorCm.tree (r :: ls) := by
        simp [batch, Packing.segment, t, List.append_assoc]
      rw [hOut] at s7
      have hAll := (((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7
      refine hAll.mono ?_
      simp only [unpackPrice, List.map_cons, List.sum_cons, List.length_cons, List.length_append,
        List.length_reverse, TreeIO.tape_len, t]
      omega
  have h0 := hAux rs []
  simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at h0
  exact (Sweep.identity DecodeTape).invoke unpack_stopped h0 (fun _ => rfl) (fun _ => rfl)
    (by intro _ h; cases h)

/-! Second deterministic transformer: strips `BitTape.output w` headers (`.mark ... .sep`) and
appends the sentinel `Packing.segment .nil` (`[.bit true, .last]`)! -/

private inductive StripPC where
  | start | header | body | pushNil | pushLast | rewind | done
  deriving DecidableEq

private instance : Fintype StripPC :=
  ⟨{.start, .header, .body, .pushNil, .pushLast, .rewind, .done}, by intro i; cases i <;> simp⟩

private def stripRule : Rule DecodeTape Cell StripPC
  | .start, v => (if (v .source).isNone then .pushNil else .header, fun _ => .stay)
  | .header, v =>
    match v .source with
    | some .sep => (.body, decBank .pop .stay .stay)
    | some _ => (.header, decBank .pop .stay .stay)
    | none => (.pushNil, fun _ => .stay)
  | .body, v =>
    match v .source with
    | some .last => (.start, decBank .pop (.push .last) .stay)
    | some c => (.body, decBank .pop (.push c) .stay)
    | none => (.pushNil, fun _ => .stay)
  | .pushNil, _ => (.pushLast, decBank .stay (.push (.bit true)) .stay)
  | .pushLast, _ => (.rewind, decBank .stay (.push .last) .stay)
  | .rewind, v =>
    match v .reverse with
    | none => (.done, fun _ => .stay)
    | some c => (.rewind, decBank .stay .pop (.push c))
  | .done, _ => (.done, fun _ => .stay)

private theorem strip_stopped : Stopped stripRule .done := fun _ => rfl

private def stripBlock : Block DecodeTape :=
  (Sweep.identity DecodeTape).call stripRule .start .done strip_stopped

private theorem strip_skip_bits (bs rest rev : List Cell) (clean : Cell.sep ∉ bs) :
    Runs stripRule .header (decBank (bs ++ .sep :: rest) rev []) .body (decBank rest rev [])
      (bs.length + 1) := by
  induction bs with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c bs ih =>
    have hc : c ≠ .sep := fun h => clean (h ▸ List.mem_cons_self)
    have h1 : Runs stripRule .header (decBank (c :: (bs ++ .sep :: rest)) rev [])
        .header (decBank (bs ++ .sep :: rest) rev []) 1 := by
      apply Runs.one
      · cases c with
        | sep => exact (hc rfl).elim
        | _ => rfl
      · intro i
        cases c with
        | sep => exact (hc rfl).elim
        | _ => cases i <;> rfl
    exact (h1.trans (ih (fun h => clean (List.mem_cons_of_mem _ h)))).mono (by simp; omega)

private theorem strip_copy_body (bs rest rev : List Cell) (clean : Cell.last ∉ bs) :
    Runs stripRule .body (decBank (bs ++ .last :: rest) rev []) .start
      (decBank rest (.last :: bs.reverse ++ rev) []) (bs.length + 1) := by
  induction bs generalizing rev with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c bs ih =>
    have hc : c ≠ .last := fun h => clean (h ▸ List.mem_cons_self)
    have h1 : Runs stripRule .body (decBank (c :: (bs ++ .last :: rest)) rev [])
        .body (decBank (bs ++ .last :: rest) (c :: rev) []) 1 := by
      apply Runs.one
      · cases c with
        | last => exact (hc rfl).elim
        | _ => rfl
      · intro i
        cases c with
        | last => exact (hc rfl).elim
        | _ => cases i <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using
      h1.trans (ih (c :: rev) (fun h => clean (List.mem_cons_of_mem _ h)))

private theorem strip_rewind (rev out : List Cell) :
    Runs stripRule .rewind (decBank [] rev out) .done (decBank [] [] (rev.reverse ++ out))
      (rev.length + 1) := by
  induction rev generalizing out with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c rev ih =>
    have h1 : Runs stripRule .rewind (decBank [] (c :: rev) out) .rewind (decBank [] rev (c :: out)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h1.trans (ih (c :: out))

private def stripPrice (w : ℕ) (ts : List T) : ℕ :=
  (ts.map fun t => w + 2 * TreeIO.width t + 5).sum + 6

private theorem strip_exec (w : ℕ) (rs : List (ℕ × T)) :
    stripBlock.Exec
      (decBank (BitTape.output w (rs.map fun p => (p.1, TreeIO.word p.2))) [] [])
      (decBank [] [] (batch id (rs.map Prod.snd) ++ Packing.segment .nil))
      (stripPrice w (rs.map Prod.snd)) := by
  have hAux : ∀ (ls : List (ℕ × T)) (rev : List Cell),
      Runs stripRule .start
        (decBank (BitTape.output w (ls.map fun p => (p.1, TreeIO.word p.2))) rev [])
        .done (decBank [] [] (rev.reverse ++ (batch id (ls.map Prod.snd) ++ Packing.segment .nil)))
        (stripPrice w (ls.map Prod.snd) + rev.length) := by
    intro ls
    induction ls with
    | nil =>
      intro rev
      have s1 : Runs stripRule .start (decBank [] rev []) .pushNil (decBank [] rev []) 1 :=
        Runs.one rfl (by intro i; cases i <;> rfl)
      have s2 : Runs stripRule .pushNil (decBank [] rev []) .pushLast (decBank [] (.bit true :: rev) []) 1 :=
        Runs.one rfl (by intro i; cases i <;> rfl)
      have s3 : Runs stripRule .pushLast (decBank [] (.bit true :: rev) [])
          .rewind (decBank [] (.last :: .bit true :: rev) []) 1 :=
        Runs.one rfl (by intro i; cases i <;> rfl)
      have s4 := strip_rewind (.last :: .bit true :: rev) []
      have hOut : (.last :: .bit true :: rev).reverse ++ [] =
          rev.reverse ++ (batch id ([] : List T) ++ Packing.segment .nil) := by
        simp [batch, Packing.segment, TreeIO.tape, TreeIO.word, bits, List.append_assoc]
      rw [hOut] at s4
      exact (((s1.trans s2).trans s3).trans s4).mono (by
        unfold stripPrice; simp [List.length_cons]; omega)
    | cons p ls ih =>
      intro rev
      let restOut := BitTape.output w (ls.map fun q => (q.1, TreeIO.word q.2))
      have hOutEq : BitTape.output w ((p :: ls).map fun q => (q.1, TreeIO.word q.2)) =
          (.mark :: bits (BitTape.high p.1 w)) ++ .sep :: (TreeIO.tape p.2 ++ .last :: restOut) := by
        simp [BitTape.output, BitTape.block, BitTape.stage, BitTape.pack, BitTape.digits,
          TreeIO.tape, bits, restOut, List.append_assoc]
      rw [hOutEq]
      have s1 : Runs stripRule .start
          (decBank ((.mark :: bits (BitTape.high p.1 w)) ++ .sep :: (TreeIO.tape p.2 ++ .last :: restOut)) rev [])
          .header
          (decBank ((.mark :: bits (BitTape.high p.1 w)) ++ .sep :: (TreeIO.tape p.2 ++ .last :: restOut)) rev []) 1 :=
        Runs.one rfl (by intro i; cases i <;> rfl)
      have hCleanSep : Cell.sep ∉ (.mark :: bits (BitTape.high p.1 w)) := by
        simp [bits]
      have s2 := strip_skip_bits (.mark :: bits (BitTape.high p.1 w))
        (TreeIO.tape p.2 ++ .last :: restOut) rev hCleanSep
      have hCleanLast : Cell.last ∉ TreeIO.tape p.2 := by simp [TreeIO.tape, bits]
      have s3 := strip_copy_body (TreeIO.tape p.2) restOut rev hCleanLast
      have s4 := ih (.last :: (TreeIO.tape p.2).reverse ++ rev)
      have hRes : (.last :: (TreeIO.tape p.2).reverse ++ rev).reverse ++
            (batch id (ls.map Prod.snd) ++ Packing.segment .nil) =
          rev.reverse ++ (batch id ((p :: ls).map Prod.snd) ++ Packing.segment .nil) := by
        simp [batch, Packing.segment, List.append_assoc]
      rw [hRes] at s4
      have hHighLen : (bits (BitTape.high p.1 w)).length = w := by
        simp [bits, BitTape.high, BitTape.low]
      exact (((s1.trans s2).trans s3).trans s4).mono (by
        simp only [stripPrice, List.map_cons, List.sum_cons, List.length_cons, List.length_append,
          List.length_reverse, hHighLen, TreeIO.tape_len]
        omega)
  have h0 := hAux rs []
  simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at h0
  exact (Sweep.identity DecodeTape).invoke strip_stopped h0 (fun _ => rfl) (fun _ => rfl)
    (by intro _ h; cases h)

/-! ### Section 4. Pass 1 (`Walk.block flattenCode`): Flatten Rows & Compute `keyW` -/

private def maxCode (A B : T) : T :=
  (T.app (T.app leCode A) B).branch A B

private theorem max_apply {A B ρ : T} {a b i j : ℕ}
    (ha : Within A ρ (num a) i) (hb : Within B ρ (num b) j) :
    Within (maxCode A B) ρ (num (max a b)) (i + j + 38 * min a.size b.size + max i j + 40) := by
  have hle := le_apply ha hb
  by_cases h : a ≤ b
  · rw [decide_eq_true h] at hle
    rw [max_eq_right h]
    exact (Within.yes hle hb).mono (by omega)
  · rw [decide_eq_false h] at hle
    rw [max_eq_left (Nat.le_of_not_ge h)]
    exact (Within.no hle ha).mono (by omega)

/-- Walk a `listTree entryTree es` updating `curMax` and emitting `cells (batch entryTree es)`.
Input: `.pair esList (num curMax)` -> Output: `.pair (cells (batch entryTree es)) (num newMax)`. -/
private def flattenLoopBody : T :=
  .branch T.arg.fst
    (.mk (.literal .nil) T.arg.snd)
    (let hd : T := T.arg.fst.fst
     let tl : T := T.arg.fst.snd
     let cur : T := T.arg.snd
     let wE : T := T.app sizeCode hd.fst
     let nxt : T := maxCode cur wE
     let recCall : T := T.self.app (T.mk tl nxt)
     let cont : T :=
       let res : T := T.arg
       let hdOrig : T := T.outer.fst.fst.fst
       let segHd : T := T.app (T.literal (.pair TreeIO.write .nil))
         (T.mk hdOrig (T.mk (T.literal (glyph .last)) res.fst))
       T.mk segHd res.snd
     cont.lam.app recCall)

private def flattenLoopCode : T := .pair flattenLoopBody .nil

private def foldKeyWidth (init : ℕ) (es : List Entry) : ℕ :=
  es.foldl (fun a b => max a (code b.1).size) init

private theorem foldKeyWidth_append (init : ℕ) (xs ys : List Entry) :
    foldKeyWidth init (xs ++ ys) = foldKeyWidth (foldKeyWidth init xs) ys := by
  simp [foldKeyWidth, List.foldl_append]

private theorem foldKeyWidth_le_max (init : ℕ) (es : List Entry) (W : ℕ)
    (hInit : init ≤ W) (hEs : ∀ e ∈ es, (code e.1).size ≤ W) :
    foldKeyWidth init es ≤ W := by
  induction es generalizing init with
  | nil => exact hInit
  | cons e es ih =>
    exact ih (max init (code e.1).size)
      (max_le hInit (hEs e List.mem_cons_self))
      (fun x hx => hEs x (List.mem_cons_of_mem _ hx))

private theorem code_size_le_foldKeyWidth (init : ℕ) (es : List Entry) (e : Entry) (he : e ∈ es) :
    (code e.1).size ≤ foldKeyWidth init es := by
  have hMono : ∀ (ys : List Entry) (z : ℕ), z ≤ foldKeyWidth z ys := by
    intro ys
    induction ys with
    | nil => intro z; exact le_rfl
    | cons a ys ih => intro z; exact (le_max_left z _).trans (ih _)
  induction es generalizing init with
  | nil => cases he
  | cons a es ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · exact (le_max_right init _).trans (hMono es _)
    · exact ih _ hmem

private theorem flattenLoop_call (es : List Entry) (cur W E : ℕ)
    (hCur : cur ≤ W) (hKeys : ∀ e ∈ es, (code e.1).size ≤ W)
    (hWid : ∀ e ∈ es, TreeIO.width (entryTree e) ≤ E) :
    Call flattenLoopCode (.pair (listTree entryTree es) (num cur))
      (.pair (cells (batch entryTree es)) (num (foldKeyWidth cur es)))
      (es.length * (40 * E + 120 * W + 120) + 12) := by
  induction es generalizing cur with
  | nil =>
    apply Call.body
    exact (Within.arg.left.no (Within.literal.mk Within.arg.right)).mono (by simp)
  | cons e es ih =>
    apply Call.body
    let ρ := TreeIO.frame flattenLoopBody (.pair (listTree entryTree (e :: es)) (num cur)) .nil
    have arg : Within T.arg ρ (.pair (.pair (entryTree e) (listTree entryTree es)) (num cur)) 2 := .arg
    have hd : Within T.arg.fst.fst ρ (entryTree e) 4 := arg.left.left
    have tl : Within T.arg.fst.snd ρ (listTree entryTree es) 4 := arg.left.right
    have hcur : Within T.arg.snd ρ (num cur) 3 := arg.right
    have hwE := BitYPre.size_apply (A := T.arg.fst.fst.fst) hd.left
    have hNext := max_apply hcur hwE
    have heKey : (code e.1).size ≤ W := hKeys e List.mem_cons_self
    have heWid : TreeIO.width (entryTree e) ≤ E := hWid e List.mem_cons_self
    have hRec := (ih (max cur (code e.1).size) (max_le hCur heKey)
      (fun x hx => hKeys x (List.mem_cons_of_mem _ hx))
      (fun x hx => hWid x (List.mem_cons_of_mem _ hx))).run Within.self (tl.mk hNext)
    let resVal := T.pair (cells (batch entryTree es)) (num (foldKeyWidth (max cur (code e.1).size) es))
    let contBody : T :=
      let res : T := T.arg
      let hdOrig : T := T.outer.fst.fst.fst
      let segHd : T := T.app (T.literal (.pair TreeIO.write .nil))
        (T.mk hdOrig (T.mk (T.literal (glyph .last)) res.fst))
      T.mk segHd res.snd
    let ρ2 := TreeIO.frame contBody resVal ρ
    have rArg : Within T.arg ρ2 resVal 2 := .arg
    have hdOut : Within T.outer.fst.fst.fst ρ2 (entryTree e) 6 := Within.outer.left.left.left
    have hTailCell : Within (.mk (.literal (glyph .last)) T.arg.fst) ρ2
        (cells (.last :: batch entryTree es)) 5 :=
      (Within.literal.mk rArg.left).mono (by omega)
    have hSer := Within.app (Within.literal (ρ := ρ2) (y := .pair TreeIO.write .nil))
      (hdOut.mk hTailCell) (writes_cells (entryTree e) (.last :: batch entryTree es) .nil)
    have hBatchEq : TreeIO.tape (entryTree e) ++ (.last :: batch entryTree es) =
        batch entryTree (e :: es) := by
      simp [batch, Packing.segment, List.append_assoc]
    rw [hBatchEq] at hSer
    have hCont : Within contBody ρ2 (.pair (cells (batch entryTree (e :: es)))
        (num (foldKeyWidth cur (e :: es)))) (40 * TreeIO.width (entryTree e) + 25) := by
      exact (hSer.mk rArg.right).mono (by omega)
    have hApp := Within.app Within.lam hRec hCont
    have hMin : min cur.size (code e.1).size.size ≤ W :=
      (min_le_left _ _).trans ((size_le_self cur).trans hCur)
    refine (arg.left.yes hApp).mono ?_
    simp only [List.length_cons, Nat.succ_mul]
    have hSzCur : cur.size ≤ W := (size_le_self cur).trans hCur
    have hSzCode : (code e.1).size.size ≤ W := (size_le_self _).trans heKey
    omega

private def flattenBody : T :=
  let esList : T := T.arg.fst.snd.snd
  let cur : T := T.arg.snd
  let res : T := T.app (T.literal flattenLoopCode) (T.mk esList cur)
  T.mk res (T.literal (.bit false))

private def flattenCode : T := .pair flattenBody .nil

private theorem flatten_step (es : List Entry) (cur W E L : ℕ)
    (hLen : es.length ≤ L) (hCur : cur ≤ W)
    (hKeys : ∀ e ∈ es, (code e.1).size ≤ W)
    (hWid : ∀ e ∈ es, TreeIO.width (entryTree e) ≤ E) :
    let M1 := L * (40 * E + 120 * W + 120) + 10 * W + 60
    Walk.Step flattenCode M1 (ReachedSignedEvaluatorCm.tree (.signed es)) (num cur)
      (batch entryTree es) (num (foldKeyWidth cur es)) := by
  intro M1
  have hCall : Call flattenCode (.pair (ReachedSignedEvaluatorCm.tree (.signed es)) (num cur))
      (.pair (.pair (cells (batch entryTree es)) (num (foldKeyWidth cur es))) (.bit false))
      (es.length * (40 * E + 120 * W + 120) + 30) := by
    apply Call.body
    let ρ := TreeIO.frame flattenBody (.pair (ReachedSignedEvaluatorCm.tree (.signed es)) (num cur)) .nil
    have arg : Within T.arg ρ (.pair (ReachedSignedEvaluatorCm.tree (.signed es)) (num cur)) 2 := .arg
    have hEs : Within T.arg.fst.snd.snd ρ (listTree entryTree es) 5 := arg.left.right.right
    have hRun := (flattenLoop_call es cur W E hCur hKeys hWid).run Within.literal (hEs.mk arg.right)
    exact (hRun.mk Within.literal).mono (by omega)
  have hTreeLen : TreeIO.width (ReachedSignedEvaluatorCm.tree (.signed es)) ≤
      es.length * (E + 1) + 15 := by
    have hList : ∀ ls : List Entry, (∀ e ∈ ls, TreeIO.width (entryTree e) ≤ E) →
        TreeIO.width (listTree entryTree ls) ≤ ls.length * (E + 1) + 1 := by
      intro ls hls
      induction ls with
      | nil => simp [BitYReconstruct.listTree, TreeIO.nil_width]
      | cons e ls ih =>
        have he := hls e List.mem_cons_self
        have hr := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        simp only [BitYReconstruct.listTree, List.foldr_cons, TreeIO.pair_width,
          List.length_cons, Nat.succ_mul] at hr ⊢
        omega
    have h1 := hList es hWid
    have hb : TreeIO.width (T.bit false) ≤ 3 := by decide
    simp only [ReachedSignedEvaluatorCm.tree, TreeIO.pair_width]
    omega
  have hBatchLen : (batch entryTree es).length ≤ es.length * (E + 1) := by
    have hAux : ∀ ls : List Entry, (∀ e ∈ ls, TreeIO.width (entryTree e) ≤ E) →
        (batch entryTree ls).length ≤ ls.length * (E + 1) := by
      intro ls hls
      induction ls with
      | nil => simp [batch]
      | cons e ls ih =>
        have he := hls e List.mem_cons_self
        have hr := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        simp only [batch, List.flatMap_cons, List.length_append, Packing.segment,
          TreeIO.tape_len, List.length_cons, List.length_nil, Nat.succ_mul] at hr ⊢
        omega
    exact hAux es hWid
  have hNew : foldKeyWidth cur es ≤ W := foldKeyWidth_le_max cur es W hCur hKeys
  have hWCur : TreeIO.width (num cur) ≤ 4 * W + 1 :=
    (width_num cur).trans (by have := size_le_self cur; omega)
  have hWNew : TreeIO.width (num (foldKeyWidth cur es)) ≤ 4 * W + 1 :=
    (width_num _).trans (by have := size_le_self (foldKeyWidth cur es); omega)
  refine ⟨es.length * (40 * E + 120 * W + 120) + 30, hCall, ?_, ?_, ?_, ?_, ?_⟩
  · have hMul := Nat.mul_le_mul_right (40 * E + 120 * W + 120) hLen
    omega
  · have hMul := Nat.mul_le_mul_right (E + 1) hLen
    have hE : L * (E + 1) ≤ L * (40 * E + 120 * W + 120) := Nat.mul_le_mul_left L (by omega)
    omega
  · omega
  · omega
  · have hMul := Nat.mul_le_mul_right (E + 1) hLen
    have hE : L * (E + 1) ≤ L * (40 * E + 120 * W + 120) := Nat.mul_le_mul_left L (by omega)
    omega

/-! ### Section 5. Pass 2 (`Walk.block radixEmitCode`): Attach `F.keyResidue` & Emit `BitTape.input` -/

/-- Prepends `rem` copies of `.bit false` onto `acc` (explicit `Within`, zero `Fast`). -/
private def padFalseBody : T :=
  .branch T.arg.fst
    T.arg.snd
    (T.self.app (.mk (predCode.app T.arg.fst) (.mk (.literal (.bit false)) T.arg.snd)))

private def padFalseCode : T := .pair padFalseBody .nil

private theorem padFalse_call (rem : ℕ) (tail : List Cell) :
    Call padFalseCode (.pair (num rem) (cells tail))
      (cells (List.replicate rem (.bit false) ++ tail))
      (rem * (15 * rem.size + 25) + 10) := by
  induction rem generalizing tail with
  | zero =>
    apply Call.body
    have h0 : Within T.arg.fst (TreeIO.frame padFalseBody (.pair (num 0) (cells tail)) .nil) .nil 3 := by
      simpa only [num_zero] using (Within.arg.left : Within T.arg.fst _ (num 0) 3)
    exact (Within.no h0 Within.arg.right).mono (by simp)
  | succ rem ih =>
    apply Call.body
    let ρ := TreeIO.frame padFalseBody (.pair (num (rem + 1)) (cells tail)) .nil
    have arg : Within T.arg ρ (.pair (num (rem + 1)) (cells tail)) 2 := .arg
    have hPred := BitYReconstructArchive.pred arg.left
    rw [Nat.add_sub_cancel] at hPred
    have hAcc : Within (.mk (.literal (.bit false)) T.arg.snd) ρ
        (cells (.bit false :: tail)) 5 :=
      (Within.literal.mk arg.right).mono (by omega)
    have hRec := (ih (.bit false :: tail)).run Within.self (hPred.mk hAcc)
    have hEq : List.replicate rem (.bit false) ++ (.bit false :: tail) =
        List.replicate (rem + 1) (.bit false) ++ tail := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hEq] at hRec
    have hSz : rem.size ≤ (rem + 1).size := Nat.size_le_size (Nat.le_succ rem)
    have hMul : rem * (15 * rem.size + 25) ≤ rem * (15 * (rem + 1).size + 25) :=
      Nat.mul_le_mul_left rem (by omega)
    refine (Within.positive arg.left (Nat.succ_pos rem) hRec).mono ?_
    have hSucc : (rem + 1) * (15 * (rem + 1).size + 25) =
        rem * (15 * (rem + 1).size + 25) + (15 * (rem + 1).size + 25) := Nat.succ_mul _ _
    omega

/-- Enriched entry tree carried through `StableRadix` into Stage 4. -/
private def enriched {N k : ℕ} (F : Family N k) (e : Entry) : T :=
  .pair (num (code e.1)) (.pair (residue N (F.keyResidue e.1)) (integer e.2))

private def enrichedRow {N k : ℕ} (F : Family N k) (e : Entry) : BitTape.Row :=
  (code e.1, TreeIO.word (enriched F e))

/-- Pass 2 body:
Input: `.pair (entryTree e) (.pair (num w0) (.pair (num budget) (.pair (num N) (.pair (num k) f))))`
Output: `.pair (.pair (cells (BitTape.incoming w0 (enrichedRow F e))) ctx2) (.bit false)`. -/
private def radixEmitBody : T :=
  let e : T := T.arg.fst
  let ctx : T := T.arg.snd
  let w0 : T := ctx.fst
  let metaT : T := ctx.snd
  let nT : T := metaT.snd.fst
  let kT : T := metaT.snd.snd.fst
  let fT : T := metaT.snd.snd.snd
  let codeT : T := e.fst
  let keyT : T := e.snd.fst
  let expT : T := e.snd.snd
  let resT : T := keyResidueCode nT kT fT keyT
  let enrT : T := T.mk codeT (T.mk resT expT)
  let tail1 : T := T.app (T.literal (.pair TreeIO.write .nil)) (T.mk enrT (T.literal (cells [.last])))
  let tail2 : T := T.mk (T.literal (glyph .mark)) (T.mk (T.literal (glyph .sep)) tail1)
  let padN : T := T.app (T.app subCode w0) (T.app sizeCode codeT)
  let tail3 : T := T.app (T.literal padFalseCode) (T.mk padN tail2)
  let rev1 : T := T.app (T.literal (.pair BitTape.Packing.rev .nil)) (T.mk codeT (T.literal .nil))
  let full : T := T.app (T.literal (.pair BitTape.Packing.rev .nil)) (T.mk rev1 tail3)
  T.mk (T.mk full ctx) (T.literal (.bit false))

private def radixEmitCode : T := .pair radixEmitBody .nil

private theorem incoming_cells_eq {N k : ℕ} (F : Family N k) (e : Entry) (w0 : ℕ)
    (hFit : (code e.1).size ≤ w0) :
    cells (BitTape.incoming w0 (enrichedRow F e)) =
      cells (((Compact.bin (code e.1)).reverse).reverse ++
        (List.replicate (w0 - (code e.1).size) (.bit false) ++
          (.mark :: .sep :: (TreeIO.tape (enriched F e) ++ [.last])))) := by
  rw [List.reverse_reverse]
  have hLow : BitTape.bits (BitTape.low (code e.1) w0) =
      Compact.bin (code e.1) ++ List.replicate (w0 - (code e.1).size) (.bit false) := by
    rw [BitTape.Mod.Update.low_eq, ← BitTape.PrePad.pad_encode hFit]
    simp [BitTape.PrePad.pad, Compact.bin, BitTape.bits]
  simp only [BitTape.incoming, BitTape.stage, BitTape.pack, BitTape.high,
    enrichedRow, TreeIO.tape, BitTape.bits]
  change cells (BitTape.bits (BitTape.low (code e.1) w0) ++
      (.mark :: .sep :: (BitTape.bits (TreeIO.word (enriched F e)) ++ [.last]))) = _
  rw [hLow, List.append_assoc]
  simp only [BitTape.bits]

private theorem radixEmit_step {N k C : ℕ} (F : Family N k) (f : T)
    (pos : 0 < N) (ready : BitYFlag.Ready F f C)
    (budget w0 W E : ℕ) (e : Entry)
    (hW0 : w0 ≤ W) (hKey : (code e.1).size ≤ w0) (hExp : e.2.natAbs.size ≤ W)
    (hEntryW : TreeIO.width (entryTree e) ≤ E) :
    let ctx2 := T.pair (num w0) (T.pair (num budget) (.pair (num N) (.pair (num k) f)))
    let M2 := keyPriceLinear N.size k.size C W + TreeIO.width ctx2 +
      E + 700 * (N.size + W) + 20 * W * W + 1500
    Walk.Step radixEmitCode M2 (entryTree e) ctx2
      (BitTape.incoming w0 (enrichedRow F e)) ctx2 := by
  intro ctx2 M2
  have hCodeW : (code e.1).size ≤ W := hKey.trans hW0
  have hEnrW : TreeIO.width (enriched F e) ≤ 4 * W + 4 * N.size + 4 * W + 15 := by
    have hc := width_num (code e.1)
    have hr := width_residue pos (F.keyResidue e.1)
    have he := width_integer e.2
    simp only [enriched, TreeIO.pair_width]
    omega
  have hCall : Call radixEmitCode (.pair (entryTree e) ctx2)
      (.pair (.pair (cells (BitTape.incoming w0 (enrichedRow F e))) ctx2) (.bit false))
      (keyPriceLinear N.size k.size C W + 40 * (8 * W + 4 * N.size + 15) +
        15 * W * W + 300 * W + 400) := by
    apply Call.body
    let ρ := TreeIO.frame radixEmitBody (.pair (entryTree e) ctx2) .nil
    have arg : Within T.arg ρ (.pair (entryTree e) ctx2) 2 := .arg
    have hE := arg.left
    have hCtx := arg.right
    have hW0' : Within T.arg.snd.fst ρ (num w0) 4 := hCtx.left
    have hN' : Within T.arg.snd.snd.snd.fst ρ (num N) 6 := hCtx.right.right.left
    have hK' : Within T.arg.snd.snd.snd.snd.fst ρ (num k) 7 := hCtx.right.right.right.left
    have hF' : Within T.arg.snd.snd.snd.snd.snd ρ f 7 := hCtx.right.right.right.right
    have hCode' : Within T.arg.fst.fst ρ (num (code e.1)) 4 := hE.left
    have hKey' : Within T.arg.fst.snd.fst ρ (keyTree e.1) 5 := hE.right.left
    have hExp' : Within T.arg.fst.snd.snd ρ (integer e.2) 5 := hE.right.right
    have hRes := key_residue_linear pos ready hN' hK' hF' hKey'
    have hEnr := hCode'.mk (hRes.mk hExp')
    have hTail1 := Within.app (Within.literal (ρ := ρ) (y := .pair TreeIO.write .nil))
      (hEnr.mk Within.literal) (writes_cells (enriched F e) [.last] .nil)
    have hTail2 := (Within.literal (y := glyph .mark)).mk ((Within.literal (y := glyph .sep)).mk hTail1)
    have hSzCode := BitYPre.size_apply hCode'
    have hPadN := BitYPre.sub_apply hW0' hSzCode
    have hTail3 := (padFalse_call (w0 - (code e.1).size)
      (.mark :: .sep :: (TreeIO.tape (enriched F e) ++ [.last]))).run
      Within.literal (hPadN.mk hTail2)
    have hCodeCells : num (code e.1) = cells (Compact.bin (code e.1)) := by
      simp [num, Compact.bin, Walk.cells_bits]
    have hCode'c : Within T.arg.fst.fst ρ (cells (Compact.bin (code e.1))) 4 := by
      simpa only [← hCodeCells] using hCode'
    have hRev1 := Within.app (Within.literal (ρ := ρ) (y := .pair BitTape.Packing.rev .nil))
      (hCode'c.mk Within.literal) (BitTape.Packing.rev_count (Compact.bin (code e.1)) [] .nil)
    rw [List.append_nil] at hRev1
    have hFull := Within.app (Within.literal (ρ := ρ) (y := .pair BitTape.Packing.rev .nil))
      (hRev1.mk hTail3) (BitTape.Packing.rev_count (Compact.bin (code e.1)).reverse _ .nil)
    rw [← incoming_cells_eq F e w0 hKey] at hFull
    have hKeyPriceMono : keyPriceLinear N.size k.size C (code e.1).size ≤
        keyPriceLinear N.size k.size C W := by
      unfold keyPriceLinear
      have h1 : (C + (code e.1).size + 2) * (159 * N.size + 192) ≤
          (C + W + 2) * (159 * N.size + 192) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hPadMul : (w0 - (code e.1).size) * (15 * (w0 - (code e.1).size).size + 25) ≤
        15 * W * W + 25 * W := by
      have hSub : w0 - (code e.1).size ≤ W := by omega
      have hSubSz : (w0 - (code e.1).size).size ≤ W := (size_le_self _).trans hSub
      nlinarith
    have hW0Sz : w0.size ≤ W := (size_le_self w0).trans hW0
    have hCSzSz : (code e.1).size.size ≤ W := (size_le_self _).trans hCodeW
    have hBinLen : (Compact.bin (code e.1)).length = (code e.1).size := Compact.bin_len _
    refine ((hFull.mk hCtx).mk Within.literal).mono ?_
    simp only [List.length_reverse, hBinLen]
    omega
  have hIncLen : (BitTape.incoming w0 (enrichedRow F e)).length ≤ w0 + (8 * W + 4 * N.size + 15) + 3 := by
    have hLowLen : (BitTape.digits (code e.1) 0 w0).length = w0 := by
      have hd : ∀ (k d r : ℕ), (BitTape.digits k d r).length = r := by
        intro k d r
        induction r generalizing d with
        | zero => rfl
        | succ r ihr => simp [BitTape.digits, ihr]
      exact hd (code e.1) 0 w0
    simp only [BitTape.incoming, BitTape.stage, BitTape.pack, BitTape.high, BitTape.low,
      BitTape.digits, enrichedRow, BitTape.bits, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_reverse]
    have hWordLen : (TreeIO.word (enriched F e)).length = TreeIO.width (enriched F e) := rfl
    rw [hLowLen, hWordLen]
    omega
  have hW2 : 15 * W * W ≤ 20 * W * W := by nlinarith
  refine ⟨_, hCall, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega

/-! ### Section 6. Pass 3 (`Walk.block foldStepCode`): Streaming Combine + Fold -/

/-- Exact single-group step matching `LiteralPublicRationalEval.fold`. -/
private def stepOutcome {N : ℕ} [NeZero N] : Outcome N (ZMod N) → ZMod N → ℤ → Outcome N (ZMod N)
  | .failed, _, _ => .failed
  | .factor d h, _, _ => .factor d h
  | .row z, r, e =>
    if e % 2 = 0 then
      if e = 0 then .row z
      else LiteralPublicFieldRoot.unitGuard r fun _ =>
        .row (z * LiteralPublicRationalEval.power r (e / 2))
    else .failed

private theorem stepOutcome_foldl {N : ℕ} [NeZero N] (r : RationalKey → ZMod N)
    (gs : List Entry) (z : ZMod N) :
    gs.foldl (fun acc e => stepOutcome acc (r e.1) e.2) (.row z) =
      LiteralPublicRationalEval.fold r gs z := by
  have hFail : ∀ ls : List Entry, ls.foldl (fun acc e => stepOutcome acc (r e.1) e.2) .failed = .failed := by
    intro ls; induction ls with | nil => rfl | cons _ _ ih => exact ih
  have hFac : ∀ (ls : List Entry) (d : ℕ) (hd : BitXHeap.Safe N d),
      ls.foldl (fun acc e => stepOutcome acc (r e.1) e.2) (.factor d hd) = .factor d hd := by
    intro ls d hd; induction ls with | nil => rfl | cons _ _ ih => exact ih
  induction gs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, LiteralPublicRationalEval.fold, stepOutcome]
    by_cases hEv : b.2 % 2 = 0
    · simp only [hEv, ↓reduceIte]
      by_cases hZ : b.2 = 0
      · simp only [hZ, ↓reduceIte]
        exact ih z
      · simp only [hZ, ↓reduceIte]
        unfold LiteralPublicFieldRoot.unitGuard
        by_cases hU : (r b.1).val.gcd N = 1
        · simp only [hU, ↓reduceIte]
          exact ih _
        · simp only [hU, ↓reduceIte]
          split_ifs with hSafe
          · exact hFac bs _ hSafe
          · exact hFail bs
    · simp only [hEv, ↓reduceIte]
      exact hFail bs

private def streamStep {N : ℕ} [NeZero N] (acc : Outcome N (ZMod N))
    (cur : Option (ℕ × ZMod N × ℤ)) (next : Option (ℕ × ZMod N × ℤ)) :
    Outcome N (ZMod N) × Option (ℕ × ZMod N × ℤ) :=
  match cur, next with
  | none, none => (acc, none)
  | none, some x => (acc, some x)
  | some (_, cr, ce), none => (stepOutcome acc cr ce, none)
  | some (ck, cr, ce), some (nk, nr, ne) =>
    if ck = nk then (acc, some (ck, cr, ce + ne))
    else (stepOutcome acc cr ce, some (nk, nr, ne))

private theorem combine_head_code : ∀ (b : Entry) (rest : List Entry),
    ∃ c cs, combine (b :: rest) = c :: cs ∧ code c.1 = code b.1
  | b, [] => ⟨b, [], rfl, rfl⟩
  | b, b' :: rest => by
    obtain ⟨c, cs, hEq, _⟩ := combine_head_code b' rest
    have hStep : combine (b :: b' :: rest) =
        if code b.1 = code c.1 then (b.1, b.2 + c.2) :: cs else b :: c :: cs := by
      unfold combine
      rw [hEq]
    rw [hStep]
    by_cases h : code b.1 = code c.1
    · rw [ite_true_eq _ _ h]
      exact ⟨(b.1, b.2 + c.2), cs, rfl, rfl⟩
    · rw [ite_false_eq _ _ h]
      exact ⟨b, c :: cs, rfl, rfl⟩

private theorem streamStep_combine_eq {N : ℕ} [NeZero N] (r : RationalKey → ZMod N) :
    ∀ (ys : List Entry) (acc : Outcome N (ZMod N)) (a : Entry) (e0 : ℤ),
      ((ys.map fun (e : Entry) => some (code e.1, r e.1, e.2)) ++ [none]).foldl
        (fun st nxt => streamStep st.1 st.2 nxt) (acc, some (code a.1, r a.1, e0)) =
      ((combine ((a.1, e0) :: ys)).foldl (fun acc' e => stepOutcome acc' (r e.1) e.2) acc, none)
  | [], acc, a, e0 => by
    simp [streamStep, combine]
  | b :: rest, acc, a, e0 => by
    rw [List.map_cons, List.cons_append, List.foldl_cons]
    dsimp only
    have hStep0 : streamStep acc (some (code a.1, r a.1, e0)) (some (code b.1, r b.1, b.2)) =
        if code a.1 = code b.1 then (acc, some (code a.1, r a.1, e0 + b.2))
        else (stepOutcome acc (r a.1) e0, some (code b.1, r b.1, b.2)) := by rfl
    rw [hStep0]
    by_cases hEq : code a.1 = code b.1
    · rw [ite_true_eq _ _ hEq]
      have hKeyEq : a.1 = b.1 := RetainedColumnCodes.rational_injective hEq
      have ih := streamStep_combine_eq r rest acc a (e0 + b.2)
      rw [ih]
      have hComb : combine ((a.1, e0) :: b :: rest) = combine ((a.1, e0 + b.2) :: rest) := by
        cases rest with
        | nil => simp [combine, hEq]
        | cons c cs =>
          obtain ⟨d, ds, hd, _⟩ := combine_head_code c cs
          have h1 : combine ((a.1, e0) :: b :: c :: cs) =
              match (if code b.1 = code d.1 then (b.1, b.2 + d.2) :: ds else b :: d :: ds) with
              | [] => [(a.1, e0)]
              | q :: qs => if code a.1 = code q.1 then (a.1, e0 + q.2) :: qs else (a.1, e0) :: q :: qs := by
            conv_lhs => unfold combine
            rw [show combine (b :: c :: cs) = if code b.1 = code d.1 then (b.1, b.2 + d.2) :: ds else b :: d :: ds by
              conv_lhs => unfold combine
              rw [hd]]
            rfl
          have h2 : combine ((a.1, e0 + b.2) :: c :: cs) =
              if code a.1 = code d.1 then (a.1, (e0 + b.2) + d.2) :: ds else (a.1, e0 + b.2) :: d :: ds := by
            conv_lhs => unfold combine
            rw [hd]
          rw [h1, h2]
          by_cases hbc : code b.1 = code d.1
          · have hac : code a.1 = code d.1 := hEq.trans hbc
            simp only [hbc, hac, ↓reduceIte, add_assoc]
          · simp only [hbc, hEq, ↓reduceIte]
      rw [hComb]
    · rw [ite_false_eq _ _ hEq]
      have ih := streamStep_combine_eq r rest (stepOutcome acc (r a.1) e0) b b.2
      rw [ih]
      obtain ⟨c, cs, hc, hcode⟩ := combine_head_code b rest
      have hne : code a.1 ≠ code c.1 := fun h => hEq (h.trans hcode)
      have hComb : combine ((a.1, e0) :: b :: rest) = (a.1, e0) :: combine (b :: rest) := by
        conv_lhs => unfold combine
        rw [hc]
        simp only [hne, ↓reduceIte]
      rw [hComb, List.foldl_cons]

private theorem streamStep_all_eq {N : ℕ} [NeZero N] (r : RationalKey → ZMod N)
    (ys : List Entry) :
    ((ys.map fun (e : Entry) => some (code e.1, r e.1, e.2)) ++ [none]).foldl
      (fun st nxt => streamStep st.1 st.2 nxt) (.row 1, none) =
    (LiteralPublicRationalEval.fold r (combine ys) 1, none) := by
  cases ys with
  | nil => rfl
  | cons a rest =>
    rw [List.map_cons, List.cons_append, List.foldl_cons]
    have h0 : streamStep (N := N) (.row 1) none (some (code a.1, r a.1, a.2)) =
        (.row 1, some (code a.1, r a.1, a.2)) := rfl
    dsimp only
    rw [h0]
    have h := streamStep_combine_eq r rest (.row 1) a a.2
    rw [h, stepOutcome_foldl]

/-- Clean running exponent invariant directly from `exponentMass ys ≤ M`! -/
private theorem streamStep_cur_bound {N : ℕ} [NeZero N] (r : RationalKey → ZMod N)
    (ys : List Entry) (M : ℕ) (hMass : exponentMass ys ≤ M) :
    ∀ (acc : Outcome N (ZMod N)) (cur : Option (ℕ × ZMod N × ℤ)),
      (∀ t, cur = some t → t.2.2.natAbs + exponentMass ys ≤ M) →
      ∀ (i : ℕ) (t : ℕ × ZMod N × ℤ),
        ((((ys.map fun (e : Entry) => some (code e.1, r e.1, e.2)) ++ [none]).take i).foldl
          (fun st nxt => streamStep st.1 st.2 nxt) (acc, cur)).2 = some t →
        t.2.2.natAbs ≤ M := by
  induction ys generalizing M with
  | nil =>
    intro acc cur hCur i t ht
    cases i with
    | zero =>
      have := hCur t ht
      simp [exponentMass] at this
      omega
    | succ i =>
      simp only [List.map_nil, List.nil_append, List.take_succ_cons, List.foldl_cons,
        List.take_nil, List.foldl_nil] at ht
      cases cur <;> simp [streamStep] at ht
  | cons b rest ih =>
    intro acc cur hCur i
    cases i with
    | zero =>
      intro t ht
      have := hCur t ht
      omega
    | succ i =>
      intro t ht
      rw [List.map_cons, List.cons_append, List.take_succ_cons, List.foldl_cons] at ht
      dsimp only at ht
      have hRestMass : exponentMass rest ≤ M := by
        simp only [BitPublicRationalReserve.exponent_cons] at hMass; omega
      cases cur with
      | none =>
        have h0 : streamStep acc none (some (code b.1, r b.1, b.2)) =
            (acc, some (code b.1, r b.1, b.2)) := rfl
        rw [h0] at ht
        refine ih M hRestMass acc (some (code b.1, r b.1, b.2)) ?_ i t ht
        intro t' ht'; cases ht'
        simpa only [BitPublicRationalReserve.exponent_cons] using hMass
      | some x =>
        rcases x with ⟨ck, cr, ce⟩
        have h0 : streamStep acc (some (ck, cr, ce)) (some (code b.1, r b.1, b.2)) =
            if ck = code b.1 then (acc, some (ck, cr, ce + b.2))
            else (stepOutcome acc cr ce, some (code b.1, r b.1, b.2)) := rfl
        rw [h0] at ht
        by_cases hEq : ck = code b.1
        · rw [ite_true_eq _ _ hEq] at ht
          refine ih M hRestMass acc (some (ck, cr, ce + b.2)) ?_ i t ht
          intro t' ht'; cases ht'
          have hPrev := hCur (ck, cr, ce) rfl
          dsimp only at hPrev ⊢
          have hTri := Int.natAbs_add_le ce b.2
          simp only [BitPublicRationalReserve.exponent_cons] at hPrev
          omega
        · rw [ite_false_eq _ _ hEq] at ht
          refine ih M hRestMass (stepOutcome acc cr ce) (some (code b.1, r b.1, b.2)) ?_ i t ht
          intro t' ht'; cases ht'
          simpa only [BitPublicRationalReserve.exponent_cons] using hMass

/-! Encode `Option (ℕ × ZMod N × ℤ)` as `.nil` (none) or `.pair (num k) (.pair (residue N r) (integer e))` (some). -/
private def curTree {N : ℕ} : Option (ℕ × ZMod N × ℤ) → T
  | none => .nil
  | some (k, r, e) => .pair (num k) (.pair (residue N r) (integer e))

private def foldStateTree {N : ℕ} (acc : Outcome N (ZMod N)) (cur : Option (ℕ × ZMod N × ℤ)) : T :=
  .pair (num N) (.pair (BitYReconstruct.outcomeTree (residue N) acc) (curTree cur))

/-- Apply `stepOutcome` to `(.pair (num N) (.pair (BitYReconstruct.outcomeTree (residue N) acc) (.pair (residue N r) (integer e))))`! -/
private def applyOneBody : T :=
  let nT : T := T.arg.fst
  let accT : T := T.arg.snd.fst
  let rT : T := T.arg.snd.snd.fst
  let eT : T := T.arg.snd.snd.snd
  let tag : T := accT.fst
  let onUnit : T :=
    let nO : T := T.outer.fst.fst
    let zO : T := T.outer.fst.snd.fst.snd.fst
    let rO : T := T.outer.fst.snd.snd.fst
    let eO : T := T.outer.fst.snd.snd.snd
    let powRes : T := (signedPowerCode (T.literal (num 0)) nO rO (divInt eO (T.literal (integer 2)))).fst
    let prod : T := timesMod nO zO powRes
    T.mk (T.mk (T.literal (.tag 1)) (T.mk prod (T.literal .nil))) (T.literal (num 0))
  let guardCall : T := (guardCode (T.literal (num 0)) nT rT onUnit.lam).fst
  let evalRow : T :=
    (zeroInt (modInt eT (T.literal (integer 2)))).branch
      (T.literal (.pair (.tag 0) .nil))
      ((zeroInt eT).branch guardCall accT)
  tag.branch accT (tag.snd.branch evalRow accT)

private def applyOneCode : T := .pair applyOneBody .nil

private def applyOneWork (nBits wExp : ℕ) : ℕ :=
  let powB := (BitPublicRationalPrice.powerPrice 0 (2 ^ nBits) (wExp + 2)).size
  let guardB := (BitPublicFieldPrice.guardPrice 0 (2 ^ nBits)).size
  guardLocal 0 (2 ^ nBits) guardB +
    signedPowerWork (nBits + (wExp + 2) + powB) +
    residueBasicCost nBits +
    BitYArithmetic.intDivCost wExp 2 + BitYArithmetic.intDivCost wExp 2 +
    400 * (nBits + wExp) + 400

private theorem guardLocal_mono_n (n₁ n₂ B : ℕ) (hn : n₁ ≤ n₂) :
    guardLocal 0 n₁ B ≤ guardLocal 0 n₂ B := by
  have hSz : n₁.size ≤ n₂.size := Nat.size_le_size hn
  unfold guardLocal guardHeadWork
  have hPow : ((0 : ℕ).size + n₁.size + 2) ^ BitYSeed.exp ModInput.guard_fast ≤
      ((0 : ℕ).size + n₂.size + 2) ^ BitYSeed.exp ModInput.guard_fast :=
    Nat.pow_le_pow_left (by omega) _
  omega

private theorem applyOne_call {N : ℕ} [NeZero N] (big : 1 < N)
    (acc : Outcome N (ZMod N)) (r : ZMod N) (e : ℤ) (wExp : ℕ)
    (hExp : e.natAbs.size ≤ wExp) :
    Call applyOneCode (.pair (num N) (.pair (BitYReconstruct.outcomeTree (residue N) acc) (.pair (residue N r) (integer e))))
      (BitYReconstruct.outcomeTree (residue N) (stepOutcome acc r e))
      (applyOneWork N.size wExp) := by
  apply Call.body
  let inp := T.pair (num N) (.pair (BitYReconstruct.outcomeTree (residue N) acc) (.pair (residue N r) (integer e)))
  let ρ := TreeIO.frame applyOneBody inp .nil
  have arg : Within T.arg ρ inp 2 := .arg
  have hN : Within T.arg.fst ρ (num N) 3 := arg.left
  have hAcc : Within T.arg.snd.fst ρ (BitYReconstruct.outcomeTree (residue N) acc) 4 := arg.right.left
  have hR : Within T.arg.snd.snd.fst ρ (residue N r) 5 := arg.right.right.left
  have hE : Within T.arg.snd.snd.snd ρ (integer e) 5 := arg.right.right.right
  cases acc with
  | failed =>
    have hTag : Within T.arg.snd.fst.fst ρ .nil 5 := hAcc.left
    exact (Within.no hTag hAcc).mono (by unfold applyOneWork; dsimp only; omega)
  | factor d safe =>
    have hTag : Within T.arg.snd.fst.fst ρ (.tag 2) 5 := hAcc.left
    exact (Within.yes hTag (Within.yes hTag.right hAcc)).mono (by unfold applyOneWork; dsimp only; omega)
  | row z =>
    have hTag : Within T.arg.snd.fst.fst ρ (.tag 1) 5 := hAcc.left
    have hMod := BitYReconstruct.mod_int hE (Within.literal (y := integer 2))
    have hPar := BitYReconstruct.zero_int hMod
    have hDivModMono : BitYArithmetic.intDivCost e.natAbs.size (2 : ℤ).natAbs.size ≤
        BitYArithmetic.intDivCost wExp 2 := by
      unfold BitYArithmetic.intDivCost
      have h1 : (2 : ℤ).natAbs.size = 2 := by decide
      rw [h1]
      gcongr
    by_cases hEv : e % 2 = 0
    · rw [decide_eq_true hEv] at hPar
      have hZero := BitYReconstruct.zero_int hE
      by_cases hZ : e = 0
      · rw [decide_eq_true hZ] at hZero
        rw [stepOutcome, ite_true_eq _ _ hEv, ite_true_eq _ _ hZ]
        refine (Within.yes hTag (Within.no hTag.right (Within.yes hPar (Within.yes hZero hAcc)))).mono ?_
        unfold applyOneWork
        dsimp only
        omega
      · rw [decide_eq_false hZ] at hZero
        simp only [stepOutcome, hEv, hZ, ↓reduceIte]
        let resVal := z * LiteralPublicRationalEval.power r (e / 2)
        let onUnitFn : Unit → BitPublicOrderClock.Run (Outcome N (ZMod N)) := fun _ => (.row resVal, 0)
        have hNLe : N ≤ 2 ^ N.size := (Nat.lt_size_self N).le
        have hGuardFit : (BitPublicModularClock.guardRun 0 r onUnitFn).2.size ≤
            (BitPublicFieldPrice.guardPrice 0 (2 ^ N.size)).size := by
          have hb := BitPublicFieldPrice.guard_bound 0 r onUnitFn 0 le_rfl
          simp only [Nat.add_zero] at hb
          have hMono : BitPublicFieldPrice.guardPrice 0 N ≤
              BitPublicFieldPrice.guardPrice 0 (2 ^ N.size) := by
            unfold BitPublicFieldPrice.guardPrice BitPublicModularClock.unitTicks
            have hSz := Nat.size_le_size hNLe
            gcongr
          exact Nat.size_le_size (hb.trans hMono)
        let onUnitBody : T :=
          let nO : T := T.outer.fst.fst
          let zO : T := T.outer.fst.snd.fst.snd.fst
          let rO : T := T.outer.fst.snd.snd.fst
          let eO : T := T.outer.fst.snd.snd.snd
          let powRes : T := (signedPowerCode (T.literal (num 0)) nO rO (divInt eO (T.literal (integer 2)))).fst
          let prod : T := timesMod nO zO powRes
          T.mk (T.mk (T.literal (.tag 1)) (T.mk prod (T.literal .nil))) (T.literal (num 0))
        have hOnUnit : (NativePrimeInstructionClock.gcdMeter r.val N).1 = 1 →
            Call (.pair onUnitBody ρ) .nil
              (runTree (BitYReconstruct.outcomeTree (residue N)) (onUnitFn ()))
              (signedPowerWork (N.size + (wExp + 2) +
                (BitPublicRationalPrice.powerPrice 0 (2 ^ N.size) (wExp + 2)).size) +
                residueBasicCost N.size + BitYArithmetic.intDivCost wExp 2 + 120) := by
          intro _
          apply Call.body
          let ρu := TreeIO.frame onUnitBody .nil ρ
          have hOut : Within T.outer.fst ρu inp 4 := Within.outer.left
          have hNu : Within T.outer.fst.fst ρu (num N) 5 := hOut.left
          have hZu : Within T.outer.fst.snd.fst.snd.fst ρu (residue N z) 8 := hOut.right.left.right.left
          have hRu : Within T.outer.fst.snd.snd.fst ρu (residue N r) 7 := hOut.right.right.left
          have hEu : Within T.outer.fst.snd.snd.snd ρu (integer e) 7 := hOut.right.right.right
          have hHalf := BitYReconstruct.div_int hEu (Within.literal (y := integer 2))
          have hHalfSz : (e / 2).natAbs.size ≤ wExp + 2 :=
            (BitPublicRationalPrice.half_width e).trans (by omega)
          have hPowFit : (BitPublicModularClock.powerRun 0 r (e / 2)).2.size ≤
              (BitPublicRationalPrice.powerPrice 0 (2 ^ N.size) (wExp + 2)).size := by
            have hb := BitPublicRationalPrice.power_bound 0 (by omega : 0 < N) r (e / 2) (wExp + 2) hHalfSz
            have hMono : BitPublicRationalPrice.powerPrice 0 N (wExp + 2) ≤
                BitPublicRationalPrice.powerPrice 0 (2 ^ N.size) (wExp + 2) := by
              unfold BitPublicRationalPrice.powerPrice BitPublicFieldPrice.inversePrice
                BitPublicModularClock.unitTicks
              have hSz := Nat.size_le_size hNLe
              gcongr
            exact Nat.size_le_size (hb.trans hMono)
          have hPow := BitYReconstruct.signed_power_counted big
            (Within.literal (ρ := ρu) (y := num 0)) hNu hRu hHalf hPowFit
          have hPowVal : (BitPublicModularClock.powerRun 0 r (e / 2)).1 =
              LiteralPublicRationalEval.power r (e / 2) :=
            BitPublicModularClock.power_value 0 (by omega) r (e / 2)
          have hPowFst := hPow.left
          rw [hPowVal] at hPowFst
          have hMul := BitYPre.mod_mul_counted (by omega : 0 < N) hNu hZu hPowFst
          have hSPMono : signedPowerWork ((0 : ℕ).size + N.size + (e / 2).natAbs.size +
              (BitPublicRationalPrice.powerPrice 0 (2 ^ N.size) (wExp + 2)).size) ≤
              signedPowerWork (N.size + (wExp + 2) +
                (BitPublicRationalPrice.powerPrice 0 (2 ^ N.size) (wExp + 2)).size) := by
            have hSz0 : (0 : ℕ).size = 0 := rfl
            unfold signedPowerWork
            have hle : (0 : ℕ).size + N.size + (e / 2).natAbs.size +
                (BitPublicRationalPrice.powerPrice 0 (2 ^ N.size) (wExp + 2)).size ≤
                N.size + (wExp + 2) +
                (BitPublicRationalPrice.powerPrice 0 (2 ^ N.size) (wExp + 2)).size := by omega
            gcongr
          exact ((Within.literal.mk (hMul.mk Within.literal)).mk Within.literal).mono (by omega)
        have hGuard := BitYReconstruct.guard_counted big (residue N) onUnitFn
          (Within.literal (ρ := ρ) (y := num 0)) hN hR Within.lam hGuardFit hOnUnit
        have hGuardVal : (BitPublicModularClock.guardRun 0 r onUnitFn).1 =
            LiteralPublicFieldRoot.unitGuard r fun _ => .row resVal :=
          BitPublicModularClock.guard_value 0 r onUnitFn
        have hGuardFst := hGuard.left
        rw [hGuardVal] at hGuardFst
        have hGLMono := guardLocal_mono_n N (2 ^ N.size)
          (BitPublicFieldPrice.guardPrice 0 (2 ^ N.size)).size hNLe
        refine (Within.yes hTag (Within.no hTag.right (Within.yes hPar (Within.no hZero hGuardFst)))).mono ?_
        unfold applyOneWork
        dsimp only
        split_ifs <;> omega
    · rw [decide_eq_false hEv] at hPar
      simp only [stepOutcome, hEv, ↓reduceIte]
      exact (Within.yes hTag (Within.no hTag.right (Within.no hPar Within.literal))).mono
        (by unfold applyOneWork; dsimp only; omega)

/-- Pass 3 `Walk` step body:
Input: `.pair (curTree nxt) (foldStateTree acc cur)`
Output: `.pair (.pair .nil (foldStateTree st.1 st.2)) (.bit false)`. -/
private def foldStepBody : T :=
  let nxt : T := T.arg.fst
  let st : T := T.arg.snd
  let nT : T := st.fst
  let accT : T := st.snd.fst
  let curT : T := st.snd.snd
  let flushCur : T :=
    T.app (T.literal applyOneCode) (T.mk nT (T.mk accT curT.snd))
  let onCurSome : T :=
    nxt.branch
      (T.mk nT (T.mk flushCur (T.literal .nil)))
      ((T.app (T.app eqCode curT.fst) nxt.fst).branch
        (T.mk nT (T.mk flushCur nxt))
        (T.mk nT (T.mk accT (T.mk curT.fst (T.mk curT.snd.fst (addInt curT.snd.snd nxt.snd.snd))))))
  let nextState : T :=
    curT.branch
      (T.mk nT (T.mk accT nxt))
      onCurSome
  T.mk (T.mk (T.literal .nil) nextState) (T.literal (.bit false))

private def foldStepCode : T := .pair foldStepBody .nil

private theorem foldStep_step {N : ℕ} [NeZero N] (big : 1 < N)
    (acc : Outcome N (ZMod N)) (cur nxt : Option (ℕ × ZMod N × ℤ)) (W : ℕ)
    (hCur : ∀ t, cur = some t → t.1.size ≤ W ∧ t.2.2.natAbs.size ≤ W)
    (hNxt : ∀ t, nxt = some t → t.1.size ≤ W ∧ t.2.2.natAbs.size ≤ W)
    (hSum : ∀ t1 t2, cur = some t1 → nxt = some t2 → t1.1 = t2.1 →
      (t1.2.2 + t2.2.2).natAbs.size ≤ W) :
    let st := streamStep acc cur nxt
    let M3 := applyOneWork N.size W + 400 * (N.size + W) + 500
    Walk.Step foldStepCode M3 (curTree nxt) (foldStateTree acc cur) [] (foldStateTree st.1 st.2) := by
  intro st M3
  have hCurW : ∀ o : Option (ℕ × ZMod N × ℤ),
      (∀ t, o = some t → t.1.size ≤ W ∧ t.2.2.natAbs.size ≤ W) →
      TreeIO.width (curTree o) ≤ 8 * W + 4 * N.size + 15 := by
    intro o ho
    cases o with
    | none => rw [curTree, TreeIO.nil_width]; omega
    | some t =>
      rcases t with ⟨tk, tr, te⟩
      obtain ⟨hk, he⟩ := ho (tk, tr, te) rfl
      dsimp only at hk he
      have h1 := width_num tk
      have h2 := width_residue (by omega : 0 < N) tr
      have h3 := width_integer te
      simp only [curTree, TreeIO.pair_width]
      omega
  have hStateW : ∀ (a : Outcome N (ZMod N)) (o : Option (ℕ × ZMod N × ℤ)),
      (∀ t, o = some t → t.1.size ≤ W ∧ t.2.2.natAbs.size ≤ W) →
      TreeIO.width (foldStateTree a o) ≤ 12 * N.size + 8 * W + 50 := by
    intro a o ho
    have h1 := width_num N
    have h2 := width_outcomeTree (by omega : 0 < N) a
    have h3 := hCurW o ho
    simp only [foldStateTree, TreeIO.pair_width]
    omega
  have hStCurBound : ∀ t, st.2 = some t → t.1.size ≤ W ∧ t.2.2.natAbs.size ≤ W := by
    intro t ht
    cases cur with
    | none =>
      cases nxt with
      | none => simp [st, streamStep] at ht
      | some x =>
        simp only [st, streamStep, Option.some.injEq] at ht
        subst ht
        exact hNxt _ rfl
    | some x =>
      rcases x with ⟨ck, cr, ce⟩
      cases nxt with
      | none => simp [st, streamStep] at ht
      | some y =>
        rcases y with ⟨nk, nr, ne⟩
        simp only [st, streamStep] at ht
        by_cases hEq : ck = nk
        · rw [ite_true_eq _ _ hEq] at ht
          cases ht
          exact ⟨(hCur _ rfl).1, hSum _ _ rfl rfl hEq⟩
        · rw [ite_false_eq _ _ hEq] at ht
          cases ht
          exact hNxt _ rfl
  have hCall : Call foldStepCode (.pair (curTree nxt) (foldStateTree acc cur))
      (.pair (.pair .nil (foldStateTree st.1 st.2)) (.bit false))
      (applyOneWork N.size W + 350 * W + 350) := by
    apply Call.body
    let ρ := TreeIO.frame foldStepBody (.pair (curTree nxt) (foldStateTree acc cur)) .nil
    have arg : Within T.arg ρ (.pair (curTree nxt) (foldStateTree acc cur)) 2 := .arg
    have hNxtW := arg.left
    have hN' : Within T.arg.snd.fst ρ (num N) 4 := arg.right.left
    have hAcc' : Within T.arg.snd.snd.fst ρ (BitYReconstruct.outcomeTree (residue N) acc) 5 := arg.right.right.left
    have hCur' : Within T.arg.snd.snd.snd ρ (curTree cur) 5 := arg.right.right.right
    cases cur with
    | none =>
      have hRes : foldStateTree st.1 st.2 = T.pair (num N) (.pair (BitYReconstruct.outcomeTree (residue N) acc) (curTree nxt)) := by
        cases nxt <;> rfl
      rw [hRes]
      exact ((Within.literal.mk (Within.no hCur' (hN'.mk (hAcc'.mk hNxtW)))).mk Within.literal).mono (by omega)
    | some x =>
      rcases x with ⟨ck, cr, ce⟩
      obtain ⟨hck, hce⟩ := hCur (ck, cr, ce) rfl
      have hFlush := (applyOne_call big acc cr ce W hce).run Within.literal (hN'.mk (hAcc'.mk hCur'.right))
      cases nxt with
      | none =>
        exact ((Within.literal.mk (Within.yes hCur'
          (Within.no hNxtW (hN'.mk (hFlush.mk Within.literal))))).mk Within.literal).mono (by omega)
      | some y =>
        rcases y with ⟨nk, nr, ne⟩
        obtain ⟨hnk, hne⟩ := hNxt (nk, nr, ne) rfl
        dsimp only at hck hce hnk hne
        have hEqTest := BitYPre.eq_apply hCur'.left hNxtW.left
        have hMinW : min ck.size nk.size ≤ W := (min_le_left _ _).trans hck
        by_cases hEq : ck = nk
        · rw [decide_eq_true hEq] at hEqTest
          have hAdd := BitYReconstruct.add_int hCur'.right.right hNxtW.right.right
          have hStEq : st = (acc, some (ck, cr, ce + ne)) := by simp [st, streamStep, hEq]
          rw [hStEq]
          exact ((Within.literal.mk (Within.yes hCur' (Within.yes hNxtW
            (Within.yes hEqTest (hN'.mk (hAcc'.mk (hCur'.left.mk (hCur'.right.left.mk hAdd)))))))).mk
            Within.literal).mono (by omega)
        · rw [decide_eq_false hEq] at hEqTest
          have hStEq : st = (stepOutcome acc cr ce, some (nk, nr, ne)) := by simp [st, streamStep, hEq]
          rw [hStEq]
          exact ((Within.literal.mk (Within.yes hCur' (Within.yes hNxtW
            (Within.no hEqTest (hN'.mk (hFlush.mk hNxtW)))))).mk
            Within.literal).mono (by omega)
  have hW2 : 15 * W * W ≤ 20 * W * W := by nlinarith
  refine ⟨_, hCall, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · have := hCurW nxt hNxt; omega
  · have := hStateW acc cur hCur; omega
  · have := hStateW st.1 st.2 hStCurBound; omega
  · simp

/-- Single-shot `TreeIO.body` initializing `foldStateTree (.row 1) none` from `ctx2`. -/
private def initFoldBody : T :=
  let nT : T := T.arg.snd.snd.fst
  let one : T := T.app (T.app zmodNatCastCode nT) (T.literal (num 1))
  let acc0 : T := T.mk (T.literal (.tag 1)) (T.mk one (T.literal .nil))
  T.mk (T.mk nT (T.mk acc0 (T.literal .nil))) (T.literal (.bit false))

private def initFoldCode : T := .pair initFoldBody .nil

private theorem initFold_call {N : ℕ} (pos : 0 < N) (w0 budget k : ℕ) (f : T) :
    Call initFoldCode
      (T.pair (num w0) (T.pair (num budget) (.pair (num N) (.pair (num k) f))))
      (.pair (foldStateTree (N := N) (.row 1) none) (.bit false))
      (BitYArithmetic.divCost 1 N + 80) := by
  apply Call.body
  let ctx2 := T.pair (num w0) (T.pair (num budget) (.pair (num N) (.pair (num k) f)))
  let ρ := TreeIO.frame initFoldBody ctx2 .nil
  have hN : Within T.arg.snd.snd.fst ρ (num N) 5 := Within.arg.right.right.left
  have hOne := residue_cast_counted (a := 1) pos hN Within.literal
  rw [Nat.cast_one] at hOne
  exact ((hN.mk ((Within.literal.mk (hOne.mk Within.literal)).mk Within.literal)).mk Within.literal).mono
    (by omega)

/-- Single-shot `TreeIO.body` extracting `ReachedRationalPortCm.report y 0` from `foldStateTree y none`. -/
private def extractReportBody : T :=
  .mk (.mk T.arg.snd.fst (.literal (num 0))) (.literal (.bit true))

private def extractReportCode : T := .pair extractReportBody .nil

private theorem extractReport_call {N : ℕ} (y : Outcome N (ZMod N)) :
    Call extractReportCode (foldStateTree y none)
      (.pair (ReachedRationalPortCm.report y 0) (.bit true)) 20 := by
  apply Call.body
  exact ((Within.arg.right.left.mk Within.literal).mk Within.literal).mono (by omega)

/-! ### Section 7. Full Streaming Machine (`Mount.hide streamEvalInner`) & `reached_fast` / `reached` -/

private inductive Scratch where
  | pick (i : Option Pick.Stack)
  | dec (i : DecodeTape)
  | walk (i : Walk.Port)
  | radix (i : StableRadix.Stack)
  | strip (i : DecodeTape)
  | tmp (i : Fin 3)
  deriving DecidableEq

private instance : Fintype Scratch where
  elems :=
    (Finset.univ.image Scratch.pick) ∪
    (Finset.univ.image Scratch.dec) ∪
    (Finset.univ.image Scratch.walk) ∪
    (Finset.univ.image Scratch.radix) ∪
    (Finset.univ.image Scratch.strip) ∪
    (Finset.univ.image Scratch.tmp)
  complete x := by
    cases x <;> simp

private abbrev Full := Tape ⊕ Scratch

private def keepTape : Full → Bool
  | .inl _ => true
  | .inr _ => false

private def pickLink : Link (Option Pick.Stack) Full :=
  ExpandedRadixRecoveryCm.injection (fun i => .inr (.pick i)) (by intro a b h; cases h; rfl)

private def decLink : Link DecodeTape Full :=
  ExpandedRadixRecoveryCm.injection (fun i => .inr (.dec i)) (by intro a b h; cases h; rfl)

private def walkLink : Link Walk.Port Full :=
  ExpandedRadixRecoveryCm.injection (fun i => .inr (.walk i)) (by intro a b h; cases h; rfl)

private def radixLink : Link StableRadix.Stack Full :=
  ExpandedRadixRecoveryCm.injection (fun i => .inr (.radix i)) (by intro a b h; cases h; rfl)

private def stripLink : Link DecodeTape Full :=
  ExpandedRadixRecoveryCm.injection (fun i => .inr (.strip i)) (by intro a b h; cases h; rfl)

private def walkPairLink : Link Pair.Port Full where
  toSlot
    | .x => some (.inr (.walk .ctx))
    | .arg => some (.inr (.tmp 0))
    | .first => some (.inr (.tmp 1))
    | .second => some (.inr (.walk .flag))
  fromSlot
    | .inr (.walk .ctx) => some .x
    | .inr (.tmp 0) => some .arg
    | .inr (.tmp 1) => some .first
    | .inr (.walk .flag) => some .second
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_|(_|_|w|_|_|t)) i h
    · cases h
    · cases h
    · cases h
    · cases w <;> cases h <;> rfl
    · cases h
    · cases h
    · fin_cases t <;> cases h <;> rfl

private def flushLink (a b : Full) (hab : a ≠ b) : Link Bool Full :=
  ExpandedRadixRecoveryCm.injection (fun x : Bool => if x then b else a) (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact (hab h).elim | exact (hab h.symm).elim)

private def pushCell (p : Full) (c : Cell) : Block Full :=
  Order.Control.one (fun _ i => if i = p then .push c else .stay)

private def popCell (p : Full) : Block Full :=
  Order.Control.one (fun _ i => if i = p then .pop else .stay)

private def viewDataAt : Full := .inl (.inl (.inl (.inr ReachedSignedViewArchiveCm.dataAt)))
private def answerSrcAt : Full := .inl (.inl (.inl (.inl PrivateMixedSparsePortCm.answerPort)))
private def statusSrcAt : Full := .inl (.inl (.inl (.inl PrivateMixedSparsePortCm.statusPort)))
private def headerSrcAt : Full := .inl (.inl (.inr (.inr (.inr true))))
private def pairXAt : Full := .inl (.inl (.inr (.inr (.inl .x))))

private def stepSelect : Block Full :=
  (((Block.copy viewDataAt (.inr (.pick (some .data))) (by nofun)).seq
    (Block.copy answerSrcAt (.inr (.pick (some .answer))) (by nofun))).seq
    (Block.copy statusSrcAt (.inr (.pick (some .status))) (by nofun))).seq
    (pickLink.subcall LedgerSelectedRowsCm.block)

private def stepUnpack : Block Full :=
  ((Block.move (.inr (.pick none)) (.inr (.dec .source)) (by nofun)).seq
    (decLink.subcall unpackBlock)).seq
    (Block.move (.inr (.dec .out)) (.inr (.walk .src)) (by nofun))

private def stepFlatten : Block Full :=
  (pushCell (.inr (.walk .ctx)) (.bit true)).seq
    (walkLink.subcall (Walk.block flattenCode))

/-- Build `tape (.pair (num w0) (metadata ...))` on `.inr (.walk .ctx)` from
`tape (num w0)` on `.inr (.walk .ctx)` and `.bit false :: tape (metadata ...)` on `headerSrcAt`. -/
private def stepBuildCtx2 : Block Full :=
  (((((((Block.copy headerSrcAt (.inr (.tmp 0)) (by nofun)).seq
      (popCell (.inr (.tmp 0)))).seq
      ((flushLink (.inr (.tmp 0)) (.inr (.tmp 1)) (by nofun)).subcall PrivateRowChronologyCm.flush)).seq
      ((flushLink (.inr (.tmp 1)) (.inr (.tmp 2)) (by nofun)).subcall PrivateRowChronologyCm.flush)).seq
      ((flushLink (.inr (.walk .ctx)) (.inr (.tmp 1)) (by nofun)).subcall PrivateRowChronologyCm.flush)).seq
      ((flushLink (.inr (.tmp 1)) (.inr (.tmp 2)) (by nofun)).subcall PrivateRowChronologyCm.flush)).seq
      (pushCell (.inr (.tmp 2)) (.bit false))).seq
      (Block.move (.inr (.tmp 2)) (.inr (.walk .ctx)) (by nofun))

private def radixBlock : Block StableRadix.Stack :=
  (Sweep.identity StableRadix.Stack).call StableRadix.rule .start .done StableRadix.stopped

private def stepRadixAndStrip : Block Full :=
  (((((walkLink.subcall (Walk.block radixEmitCode)).seq
    (Block.move (.inr (.walk .src)) (.inr (.radix .src)) (by nofun))).seq
    (radixLink.subcall radixBlock)).seq
    (Block.move (.inr (.radix .src)) (.inr (.strip .source)) (by nofun))).seq
    (stripLink.subcall stripBlock)).seq
    (Block.move (.inr (.strip .out)) (.inr (.walk .src)) (by nofun))

private def stepFold : Block Full :=
  ((pushCell (.inr (.walk .flag)) (.bit true)).seq
    (walkPairLink.subcall (TreeIO.body initFoldCode))).seq
    (walkLink.subcall (Walk.block foldStepCode))

private def stepPublish : Block Full :=
  (((pushCell (.inr (.walk .flag)) (.bit true)).seq
    (walkPairLink.subcall (TreeIO.body extractReportCode))).seq
    (Block.clear pairXAt)).seq
    (Block.move (.inr (.walk .ctx)) pairXAt (by nofun))

private def workSteps : Block Full :=
  (((((stepSelect.seq stepUnpack).seq stepFlatten).seq stepBuildCtx2).seq
    stepRadixAndStrip).seq stepFold).seq stepPublish

private def streamEvalInner : Block Full :=
  workSteps.seq (Sweep.program keepTape)

private def streamEvalBlock : Block Tape := Mount.hide streamEvalInner

def block : Block Tape :=
  ((viewWire.subcall PrivateMixedRationalViewCm.block).seq streamEvalBlock).seq
    PrivateMixedRationalResultCm.block

/-! Helper lemmas for `pushCell`, `popCell`, `flushLink`, and `TreeIO.body` on `Full`. -/

private theorem pushCell_exec (p : Full) (c : Cell) (m : Store Full Cell) :
    (pushCell p c).Exec m (Function.update m p (c :: m p)) 1 := by
  apply Order.Control.exec
  intro i
  by_cases h : i = p
  · subst h; simp [Cmd.act]
  · simp [h, Cmd.act]

private theorem popCell_exec (p : Full) (c : Cell) (cs : List Cell) (m : Store Full Cell)
    (hm : m p = c :: cs) :
    (popCell p).Exec m (Function.update m p cs) 1 := by
  apply Order.Control.exec
  intro i
  by_cases h : i = p
  · subst h; simp [hm, Cmd.act]
  · simp [h, Cmd.act]

private theorem flushLink_exec (a b : Full) (hab : a ≠ b) (m : Store Full Cell) (xs ys : List Cell)
    (ha : m a = xs.reverse) (hb : m b = ys) :
    ((flushLink a b hab).subcall PrivateRowChronologyCm.flush).Exec
      m (Function.update (Function.update m a []) b (xs ++ ys)) (xs.length + 1) := by
  apply (flushLink a b hab).subrun (PrivateRowChronologyCm.flush_exec xs ys)
  · intro x; cases x <;> simp [flushLink, ExpandedRadixRecoveryCm.injection, Link.get, PrivateRowChronologyCm.bank, ha, hb]
  · intro x; cases x <;> simp [flushLink, ExpandedRadixRecoveryCm.injection, Link.get, PrivateRowChronologyCm.bank, hab]
  · intro p hp
    have hna : p ≠ a := by
      rintro rfl
      have := (flushLink p b hab).forward false p (by simp [flushLink, ExpandedRadixRecoveryCm.injection])
      rw [this] at hp; cases hp
    have hnb : p ≠ b := by
      rintro rfl
      have := (flushLink a p hab).forward true p (by simp [flushLink, ExpandedRadixRecoveryCm.injection])
      rw [this] at hp; cases hp
    simp [hna, hnb]

/-! Closed-form, reply-independent work ceiling for `PrivateMixedRationalTailCm.block`. -/
open private projectCode ticks from ReachedRationalPortCm

def rationalPortCap (N : ℕ) : ℕ :=
  let tokW := 4 * N.size + 30
  let nSteps := (BitXCursor.Heap.mountOps projectCode).length +
    9 * tokW + 11 * (0 : ℕ).size + 15 + 12 + 8 + (93 * (40 * tokW + 45) + 6)
  let y := (BitYBatch.pack 0 0).size
  3 + 1 + (Pack.price 0 0 + 1 +
    (Arena.segmentCost tokW y nSteps + 1 + Extract.price (tokW + y + nSteps) N.size 2 nSteps)) +
    1 + (5 * N.size + 10)

private theorem rationalPort_price_le {N : ℕ} (pos : 0 < N) (y : Outcome N (ZMod N)) :
    ReachedRationalPortCm.price y 0 ≤ rationalPortCap N := by
  have hRepW : TreeIO.width (ReachedRationalPortCm.report y 0) ≤ 4 * N.size + 30 := by
    have hO := width_outcomeTree pos y
    have hZ : TreeIO.width (num 0) = 1 := by decide
    simp only [ReachedRationalPortCm.report, BitYReconstruct.runTree, TreeIO.pair_width]
    omega
  have hVal : (ReachedRationalPortCm.value y).size ≤ N.size := by
    cases y with
    | failed => simp [ReachedRationalPortCm.value]
    | row z =>
      let _ : NeZero N := ⟨pos.ne'⟩
      exact Nat.size_le_size (ZMod.val_lt z).le
    | factor d safe =>
      exact Nat.size_le_size safe.2.1.le
  have hTag : (ReachedRationalPortCm.tagNumber y).size ≤ 2 := by
    cases y
    · change (0 : ℕ).size ≤ 2; decide
    · change (1 : ℕ).size ≤ 2; decide
    · change (2 : ℕ).size ≤ 2; decide
  unfold ReachedRationalPortCm.price rationalPortCap Pair.cost Arena.segmentCost Boot.price
    Arena.work Arena.tick Extract.price Arena.price BitZGate.fuel ticks
  dsimp only
  rw [TreeIO.size]
  gcongr

def streamEvalWorkCap (N k C fWidth w : ℕ) (p : Caps)
    (rs : List SignedRow) : ℕ :=
  let srcRows := ReachedSignedRationalArchiveCm.rows rs
  let maxRows := srcRows.length
  let maxEntries := maxRows * p.rowLength
  let W := p.width
  let E := 8 * W + 4 * W + 25
  let viewLen := (ReachedSignedRationalArchiveCm.payload rs).length
  let ansLen := maxRows * (w + 4)
  let maxRowTreeW := p.rowLength * (E + 1) + 15
  let maxFragCells := maxRows * (maxRowTreeW + 1)
  let maxFramed := maxRows * (3 * (maxRowTreeW + 1) + 4)
  let cSelect := 3 * viewLen + 4 + 1 + (3 * ansLen + 4) + 1 + 7 + 1 +
    (2 * ansLen + 2 + 1 + Pick.Filter.price maxRows maxRows viewLen + 1 +
      (maxRows * (3 * (maxRowTreeW + 1) + 3) + maxFramed + 2))
  let cUnpack := (4 * maxFramed + 7) + 1 + (maxRows * (4 * maxRowTreeW + 8) + 2) + 1 +
    (4 * maxFragCells + 7)
  let M1 := p.rowLength * (40 * E + 120 * W + 120) + 10 * W + 60
  let cFlatten := 1 + 1 + Walk.price flattenCode M1 maxRows
  let metaW := 4 * p.budget.size + 4 * N.size + 4 * k.size + fWidth + 10
  let ctx2W := 4 * W + metaW + 5
  let cCtx2 := 3 * (metaW + 1) + 4 + 1 + 1 + 1 + (metaW + 1) + 1 + (metaW + 1) + 1 +
    (4 * W + 2) + 1 + (4 * W + 2) + 1 + 1 + 1 + (4 * ctx2W + 7)
  let M2 := keyPriceLinear N.size k.size C W + ctx2W + E + 700 * (N.size + W) + 20 * W * W + 1500
  let maxRadixRow := W + (8 * W + 4 * N.size + 15) + 3
  let maxRadixCells := maxEntries * maxRadixRow
  let cRadixEmit := Walk.price radixEmitCode M2 maxEntries
  let cRadixSort := (4 * maxRadixCells + 7) + 1 + (W * (3 * maxRadixCells + 3) + 1) + 1 +
    (4 * maxRadixCells + 7) + 1 +
    (maxEntries * (W + 2 * (8 * W + 4 * N.size + 15) + 5) + 6) + 1 +
    (4 * (maxEntries * (8 * W + 4 * N.size + 16) + 2) + 7)
  let cInitFold := 1 + 1 + TreeIO.cubic initFoldCode
    (40 * ctx2W + 40 * (12 * N.size + 8 * W + 50) + (BitYArithmetic.divCost 1 N + 80) + 40)
  let M3 := applyOneWork N.size W + 400 * (N.size + W) + 500
  let cFold := cInitFold + 1 + Walk.price foldStepCode M3 (maxEntries + 1)
  let cPublish := 1 + 1 + TreeIO.cubic extractReportCode
    (40 * (12 * N.size + 8 * W + 50) + 40 * (4 * N.size + 30) + 60) + 1 + 3 + 1 +
    (4 * (4 * N.size + 30) + 7)
  cSelect + 1 + cUnpack + 1 + cFlatten + 1 + cCtx2 + 1 +
    (cRadixEmit + 1 + cRadixSort) + 1 + cFold + 1 + cPublish

def rationalTailCap (N k C fWidth w : ℕ) (p : Caps)
    (rs : List SignedRow) : ℕ :=
  ReachedSignedRationalArchiveCm.total rs + 1 +
    (2 * streamEvalWorkCap N k C fWidth w p rs + 2) + 1 + rationalPortCap N

/-! Execute `workSteps` and `streamEvalBlock` on `PrivateMixedRationalResultCm.bank (waiting views head) (Compact.bin N)`. -/

private theorem streamEval_exec {N k C : ℕ} (w : ℕ) (p : Caps) (F : Family N k) (f : T)
    (live : Store Live Cell) (rs : List SignedRow) (reply : Pick.Answer)
    (answer : live PrivateMixedSparsePortCm.answerPort = Validate.binary w reply)
    (status : live PrivateMixedSparsePortCm.statusPort = [.bit reply.isSome])
    (big : 1 < N) (ready : BitYFlag.Ready F f C) (fits : Fit p F rs reply) :
    let y := eval p F rs reply
    let views := PrivateMixedRationalViewCm.prepared live rs
    let head := ReachedSignedEvaluatorCm.header p.budget N k f
    let startTape := PrivateMixedRationalResultCm.bank (waiting views head) (Compact.bin N)
    ∃ (mid : Store Run Cell) (paid : ℕ),
      streamEvalBlock.Exec startTape (PrivateMixedRationalResultCm.bank mid (Compact.bin N)) paid ∧
      (∀ q : Pair.Port, mid (.inr (.inr (.inl q))) = TreeIO.state (ReachedRationalPortCm.report y.1 0) true q) ∧
      (∀ i, mid (.inl (.inl i)) = live i) ∧
      (∀ q, mid (.inl q) = views q) ∧
      ((reply.getD []).length ≤ rs.length →
       paid ≤ 2 * streamEvalWorkCap N k C (TreeIO.width f) w p rs + 2) := by
  intro y views head startTape
  let _ : NeZero N := ⟨by omega⟩
  let pos : 0 < N := by omega
  let srcRows := ReachedSignedRationalArchiveCm.rows rs
  let selRows := picked rs reply
  let xs := ReachedSignedEvaluatorCm.signed selRows
  let sortedXs := sorted xs
  let W := p.width
  let E := 8 * W + 4 * W + 25
  have hSelSub : ∀ r ∈ selRows, r ∈ srcRows := by
    intro r hr
    unfold selRows picked ReachedSignedEvaluatorCm.picked SelectedRationalRootsCm.chosen at hr
    have hMem : ∀ {α : Type} (ls : List α) (ks : List (ℕ × ZMod 2)) (x : α),
        x ∈ Pick.chosen ls ks → x ∈ ls := by
      intro α ls ks x hx
      obtain ⟨⟨y, k⟩, hmem, hsome⟩ := List.mem_filterMap.mp hx
      have hy : y ∈ ls := (List.of_mem_zip hmem).1
      split_ifs at hsome
      cases hsome; exact hy
    exact hMem srcRows (reply.getD []) r hr
  have hSelLen : selRows.length ≤ srcRows.length := Pick.chosen_length _ _
  have hSelSigned : ∀ r ∈ selRows, ∃ es, r = .signed es := by
    intro r hr
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp (hSelSub r hr)
    exact ⟨ExpandedSignedSplitCm.rationalPart s.entries, rfl⟩
  have hXsLen : xs.length ≤ srcRows.length * p.rowLength := by
    have h1 : xs.length ≤ selRows.length * p.rowLength := by
      unfold xs ReachedSignedEvaluatorCm.signed
      rw [List.length_flatMap]
      have hSum : ∀ ls : List ReachedSignedEvaluatorCm.Source,
          (∀ r ∈ ls, (ReachedSignedEvaluatorCm.entries r).length ≤ p.rowLength) →
          (ls.map fun r => (ReachedSignedEvaluatorCm.entries r).length).sum ≤ ls.length * p.rowLength := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons r ls ih =>
          have h1 := hls r List.mem_cons_self
          have h2 := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          omega
      exact hSum selRows (fun r hr => (fits.rows r hr).2.1)
    exact h1.trans (Nat.mul_le_mul_right p.rowLength hSelLen)
  have hXsKeyW : ∀ e ∈ xs, (code e.1).size ≤ W := fun e he =>
    (key_widths_le xs e he).trans fits.keys
  have hXsExpW : ∀ e ∈ xs, e.2.natAbs.size ≤ W := fun e he =>
    (Nat.size_le_size (BitPublicRationalReserve.exponent_member xs e he)).trans fits.mass
  have hXsEntryW : ∀ e ∈ xs, TreeIO.width (entryTree e) ≤ E := fun e he =>
    (width_entryTree e).trans (by have := hXsKeyW e he; have := hXsExpW e he; omega)
  -- Helper: `s0` is `Block.fill Scratch startTape`
  let s0 : Store Full Cell := Block.fill Scratch startTape
  -- Step 1: `stepSelect`
  let viewWords := ReachedSignedEvaluatorCm.view srcRows
  let viewPayload := ReachedSignedRationalArchiveCm.payload rs
  let ansCells := Validate.binary w reply
  let statCells := [Cell.bit reply.isSome]
  let s1a := Function.update s0 (.inr (.pick (some .data))) viewPayload
  let s1b := Function.update s1a (.inr (.pick (some .answer))) ansCells
  let s1c := Function.update s1b (.inr (.pick (some .status))) statCells
  have hCopyView : (Block.copy viewDataAt (.inr (.pick (some .data))) (by nofun)).Exec
      s0 s1a (3 * viewPayload.length + 4) :=
    Block.copy_exec viewDataAt (.inr (.pick (some .data))) (by nofun) rfl rfl (by simp [s1a])
      (by intro i hi; simp [s1a, hi])
  have hCopyAns : (Block.copy answerSrcAt (.inr (.pick (some .answer))) (by nofun)).Exec
      s1a s1b (3 * ansCells.length + 4) :=
    Block.copy_exec answerSrcAt (.inr (.pick (some .answer))) (by nofun)
      (by simp [s1a, answerSrcAt, s0, Block.fill, startTape, views,
        PrivateMixedRationalResultCm.bank, waiting, PrivateMixedRationalRunCm.bank,
        PrivateMixedRationalViewCm.prepared, PrivateMixedRationalViewCm.bank, answer, ansCells])
      (by simp [s1a, s0, Block.fill]) (by simp [s1b]) (by intro i hi; simp [s1b, hi])
  have hCopyStat : (Block.copy statusSrcAt (.inr (.pick (some .status))) (by nofun)).Exec
      s1b s1c (3 * statCells.length + 4) :=
    Block.copy_exec statusSrcAt (.inr (.pick (some .status))) (by nofun)
      (by simp [s1b, s1a, statusSrcAt, s0, Block.fill, startTape, views,
        PrivateMixedRationalResultCm.bank, waiting, PrivateMixedRationalRunCm.bank,
        PrivateMixedRationalViewCm.prepared, PrivateMixedRationalViewCm.bank, status, statCells])
      (by simp [s1b, s1a, s0, Block.fill]) (by simp [s1c]) (by intro i hi; simp [s1c, hi])
  let pickOut := LedgerSelectedRowsCm.output viewWords reply
  let s1 := ExpandedRadixRecoveryCm.overlay pickLink s1c pickOut
  have hPickRun : (pickLink.subcall LedgerSelectedRowsCm.block).Exec s1c s1
      (LedgerSelectedRowsCm.selectionPrice w viewWords reply) := by
    apply ExpandedRadixRecoveryCm.sub pickLink (fun i => .inr (.pick i)) (fun _ => rfl)
      (LedgerSelectedRowsCm.exec w viewWords reply)
    intro i
    cases i with
    | none =>
      simp only [s1c, s1b, s1a, s0, Block.fill,
        Function.update_of_ne (by nofun : (Sum.inr (.pick none) : Full) ≠ .inr (.pick (some .status))),
        Function.update_of_ne (by nofun : (Sum.inr (.pick none) : Full) ≠ .inr (.pick (some .answer))),
        Function.update_of_ne (by nofun : (Sum.inr (.pick none) : Full) ≠ .inr (.pick (some .data)))]
      rfl
    | some q =>
      cases q
      · simp only [s1c, s1b, s1a,
          Function.update_of_ne (by nofun : (Sum.inr (.pick (some .data)) : Full) ≠ .inr (.pick (some .status))),
          Function.update_of_ne (by nofun : (Sum.inr (.pick (some .data)) : Full) ≠ .inr (.pick (some .answer))),
          Function.update_self]
        rfl
      · simp only [s1c, s1b,
          Function.update_of_ne (by nofun : (Sum.inr (.pick (some .answer)) : Full) ≠ .inr (.pick (some .status))),
          Function.update_self]
        rfl
      · simp only [s1c, Function.update_self]; rfl
      · simp only [s1c, s1b, s1a, s0, Block.fill,
          Function.update_of_ne (by nofun : (Sum.inr (.pick (some .rows)) : Full) ≠ .inr (.pick (some .status))),
          Function.update_of_ne (by nofun : (Sum.inr (.pick (some .rows)) : Full) ≠ .inr (.pick (some .answer))),
          Function.update_of_ne (by nofun : (Sum.inr (.pick (some .rows)) : Full) ≠ .inr (.pick (some .data)))]
        rfl
      · simp only [s1c, s1b, s1a, s0, Block.fill,
          Function.update_of_ne (by nofun : (Sum.inr (.pick (some .ids)) : Full) ≠ .inr (.pick (some .status))),
          Function.update_of_ne (by nofun : (Sum.inr (.pick (some .ids)) : Full) ≠ .inr (.pick (some .answer))),
          Function.update_of_ne (by nofun : (Sum.inr (.pick (some .ids)) : Full) ≠ .inr (.pick (some .data)))]
        rfl
  have hStep1 : stepSelect.Exec s0 s1 _ := (((hCopyView.seq hCopyAns).seq hCopyStat).seq hPickRun)
  -- Step 2: `stepUnpack`
  have hChosenEq : LedgerSelectedRowsCm.chosen viewWords reply =
      selRows.map ReachedSignedEvaluatorCm.fragment :=
    SelectedRationalRootsCm.chosen_map ReachedSignedEvaluatorCm.fragment srcRows reply
  have hPickNone : s1 (.inr (.pick none)) =
      LedgerSelectedRowsCm.framed (selRows.map ReachedSignedEvaluatorCm.fragment) := by
    rw [show s1 (.inr (.pick none)) = pickOut none from
      ExpandedRadixRecoveryCm.overlay_at pickLink s1c pickOut (i := none) rfl]
    change LedgerSelectedRowsCm.framed (LedgerSelectedRowsCm.chosen viewWords reply) = _
    rw [hChosenEq]
  let framedCells := LedgerSelectedRowsCm.framed (selRows.map ReachedSignedEvaluatorCm.fragment)
  let s2a := Function.update (Function.update s1 (.inr (.pick none)) []) (.inr (.dec .source)) framedCells
  have hMovePick : (Block.move (.inr (.pick none)) (.inr (.dec .source)) (by nofun)).Exec
      s1 s2a (4 * framedCells.length + 7) :=
    Block.move_exec _ _ (by nofun) hPickNone
      (by
        dsimp only [s1]
        rw [ExpandedRadixRecoveryCm.overlay_off pickLink s1c pickOut
          (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
        simp [s1c, s1b, s1a, s0, Block.fill])
      (by simp [s2a]) (by simp [s2a]) (by intro i h1 h2; simp [s2a, h1, h2])
  let s2b := ExpandedRadixRecoveryCm.overlay decLink s2a (decBank [] [] (batch ReachedSignedEvaluatorCm.tree selRows))
  have hUnpackRun : (decLink.subcall unpackBlock).Exec s2a s2b (unpackPrice selRows) := by
    apply ExpandedRadixRecoveryCm.sub decLink (fun i => .inr (.dec i)) (fun _ => rfl)
      (unpack_exec selRows)
    intro i; cases i
    · simp [s2a, decBank, framedCells]
    · simp only [s2a, decBank, Function.update_of_ne (by nofun : (Sum.inr (.dec .reverse) : Full) ≠ .inr (.dec .source)),
        Function.update_of_ne (by nofun : (Sum.inr (.dec .reverse) : Full) ≠ .inr (.pick none))]
      dsimp only [s1]
      rw [ExpandedRadixRecoveryCm.overlay_off pickLink s1c pickOut
        (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
      simp [s1c, s1b, s1a, s0, Block.fill]
    · simp only [s2a, decBank, Function.update_of_ne (by nofun : (Sum.inr (.dec .out) : Full) ≠ .inr (.dec .source)),
        Function.update_of_ne (by nofun : (Sum.inr (.dec .out) : Full) ≠ .inr (.pick none))]
      dsimp only [s1]
      rw [ExpandedRadixRecoveryCm.overlay_off pickLink s1c pickOut
        (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
      simp [s1c, s1b, s1a, s0, Block.fill]
  let batchTrees := batch ReachedSignedEvaluatorCm.tree selRows
  let s2 := Function.update (Function.update s2b (.inr (.dec .out)) []) (.inr (.walk .src)) batchTrees
  have hDecOut : s2b (.inr (.dec .out)) = batchTrees :=
    ExpandedRadixRecoveryCm.overlay_at decLink s2a _ (i := .out) rfl
  have hWalkBlank : ∀ q : Walk.Port, s2b (.inr (.walk q)) = [] := by
    intro q
    dsimp only [s2b]
    rw [ExpandedRadixRecoveryCm.overlay_off decLink s2a _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s2a, Function.update_of_ne (by nofun : (Sum.inr (.walk q) : Full) ≠ .inr (.dec .source)),
      Function.update_of_ne (by nofun : (Sum.inr (.walk q) : Full) ≠ .inr (.pick none))]
    dsimp only [s1]
    rw [ExpandedRadixRecoveryCm.overlay_off pickLink s1c pickOut
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp [s1c, s1b, s1a, s0, Block.fill]
  have hMoveDec : (Block.move (.inr (.dec .out)) (.inr (.walk .src)) (by nofun)).Exec
      s2b s2 (4 * batchTrees.length + 7) :=
    Block.move_exec _ _ (by nofun) hDecOut (hWalkBlank .src) (by simp [s2]) (by simp [s2])
      (by intro i h1 h2; simp [s2, h1, h2])
  have hStep2 : stepUnpack.Exec s1 s2 _ := (hMovePick.seq hUnpackRun).seq hMoveDec
  -- Step 3: `stepFlatten`
  let s3a := Function.update s2 (.inr (.walk .ctx)) [.bit true]
  have hPushNil : (pushCell (.inr (.walk .ctx)) (.bit true)).Exec s2 s3a 1 := by
    have h := pushCell_exec (.inr (.walk .ctx)) (.bit true) s2
    have hBlank : s2 (.inr (.walk .ctx)) = [] := by
      simp only [s2, Function.update_of_ne (by nofun : (Sum.inr (.walk .ctx) : Full) ≠ .inr (.walk .src)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .ctx) : Full) ≠ .inr (.dec .out))]
      exact hWalkBlank .ctx
    simpa only [hBlank] using h
  let M1 := p.rowLength * (40 * E + 120 * W + 120) + 10 * W + 60
  let w0 := foldKeyWidth 0 xs
  have hFlattenRounds : ∀ (ls : List ReachedSignedEvaluatorCm.Source) (cur : ℕ),
      (∀ r ∈ ls, ∃ es, r = .signed es) →
      (∀ r ∈ ls, (ReachedSignedEvaluatorCm.entries r).length ≤ p.rowLength) →
      cur ≤ W →
      (∀ e ∈ ReachedSignedEvaluatorCm.signed ls, (code e.1).size ≤ W ∧ TreeIO.width (entryTree e) ≤ E) →
      Walk.Rounds flattenCode M1 (batch ReachedSignedEvaluatorCm.tree ls) (num cur)
        (batch entryTree (ReachedSignedEvaluatorCm.signed ls))
        (num (foldKeyWidth cur (ReachedSignedEvaluatorCm.signed ls))) ls.length := by
    intro ls
    induction ls with
    | nil => intro cur _ _ _ _; exact .stop _
    | cons r ls ih =>
      intro cur hSig hRLen hCur hEnt
      obtain ⟨es, rfl⟩ := hSig r List.mem_cons_self
      have hEsLen : es.length ≤ p.rowLength := hRLen (.signed es) List.mem_cons_self
      have hEsKey : ∀ e ∈ es, (code e.1).size ≤ W := fun e he =>
        (hEnt e (by simp [ReachedSignedEvaluatorCm.signed, ReachedSignedEvaluatorCm.entries, he])).1
      have hEsWid : ∀ e ∈ es, TreeIO.width (entryTree e) ≤ E := fun e he =>
        (hEnt e (by simp [ReachedSignedEvaluatorCm.signed, ReachedSignedEvaluatorCm.entries, he])).2
      have hStep := flatten_step es cur W E p.rowLength hEsLen hCur hEsKey hEsWid
      have hRest := ih (foldKeyWidth cur es)
        (fun x hx => hSig x (List.mem_cons_of_mem _ hx))
        (fun x hx => hRLen x (List.mem_cons_of_mem _ hx))
        (foldKeyWidth_le_max cur es W hCur hEsKey)
        (fun e he => hEnt e (by
          simp only [ReachedSignedEvaluatorCm.signed, List.flatMap_cons, List.mem_append]
          exact Or.inr he))
      simpa only [batch, List.flatMap_cons, List.flatMap_append, ReachedSignedEvaluatorCm.signed,
        ReachedSignedEvaluatorCm.entries, foldKeyWidth_append, List.length_cons] using
        Walk.Rounds.step hStep hRest
  have hFR := hFlattenRounds selRows 0 hSelSigned (fun r hr => (fits.rows r hr).2.1) (Nat.zero_le W)
    (fun e he => ⟨hXsKeyW e he, hXsEntryW e he⟩)
  let s3 := ExpandedRadixRecoveryCm.overlay walkLink s3a (Walk.place (batch entryTree xs) (num w0) [])
  have hFlattenRun : (walkLink.subcall (Walk.block flattenCode)).Exec s3a s3
      (Walk.price flattenCode M1 selRows.length) := by
    apply ExpandedRadixRecoveryCm.sub walkLink (fun i => .inr (.walk i)) (fun _ => rfl)
      (Walk.Rounds.exec hFR)
    intro i; cases i
    · simp [s3a, s2, Walk.place, Walk.bank, batchTrees]
    · simp [s3a, Walk.place, Walk.bank, num_zero, TreeIO.tape, TreeIO.word, bits]
    · simp only [s3a, s2, Walk.place, Walk.bank,
        Function.update_of_ne (by nofun : (Sum.inr (.walk .out) : Full) ≠ .inr (.walk .ctx)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .out) : Full) ≠ .inr (.walk .src)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .out) : Full) ≠ .inr (.dec .out))]
      exact (hWalkBlank .out).symm
    · simp only [s3a, s2, Walk.place, Walk.bank,
        Function.update_of_ne (by nofun : (Sum.inr (.walk .tmp) : Full) ≠ .inr (.walk .ctx)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .tmp) : Full) ≠ .inr (.walk .src)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .tmp) : Full) ≠ .inr (.dec .out))]
      exact (hWalkBlank .tmp).symm
    · simp only [s3a, s2, Walk.place, Walk.bank,
        Function.update_of_ne (by nofun : (Sum.inr (.walk .flag) : Full) ≠ .inr (.walk .ctx)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .flag) : Full) ≠ .inr (.walk .src)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .flag) : Full) ≠ .inr (.dec .out))]
      exact (hWalkBlank .flag).symm
  have hStep3 : stepFlatten.Exec s2 s3 _ := hPushNil.seq hFlattenRun
  -- Step 4: `stepBuildCtx2`
  let metaT := T.pair (num p.budget) (.pair (num N) (.pair (num k) f))
  let ctx2 := T.pair (num w0) metaT
  have hTmpBlank : ∀ t : Fin 3, s3 (.inr (.tmp t)) = [] := by
    intro t
    dsimp only [s3]
    rw [ExpandedRadixRecoveryCm.overlay_off walkLink s3a _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s3a, s2,
      Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.walk .ctx)),
      Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.walk .src)),
      Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.dec .out))]
    dsimp only [s2b]
    rw [ExpandedRadixRecoveryCm.overlay_off decLink s2a _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s2a,
      Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.dec .source)),
      Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.pick none))]
    dsimp only [s1]
    rw [ExpandedRadixRecoveryCm.overlay_off pickLink s1c pickOut
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp [s1c, s1b, s1a, s0, Block.fill]
  have hHeaderOnS3 : s3 headerSrcAt = .bit false :: TreeIO.tape metaT := by
    dsimp only [s3]
    rw [ExpandedRadixRecoveryCm.overlay_off walkLink s3a _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s3a, s2,
      Function.update_of_ne (by nofun : headerSrcAt ≠ .inr (.walk .ctx)),
      Function.update_of_ne (by nofun : headerSrcAt ≠ .inr (.walk .src)),
      Function.update_of_ne (by nofun : headerSrcAt ≠ .inr (.dec .out))]
    dsimp only [s2b]
    rw [ExpandedRadixRecoveryCm.overlay_off decLink s2a _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s2a,
      Function.update_of_ne (by nofun : headerSrcAt ≠ .inr (.dec .source)),
      Function.update_of_ne (by nofun : headerSrcAt ≠ .inr (.pick none))]
    dsimp only [s1]
    rw [ExpandedRadixRecoveryCm.overlay_off pickLink s1c pickOut
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp [s1c, s1b, s1a, s0, Block.fill, headerSrcAt, startTape, head,
      PrivateMixedRationalResultCm.bank, waiting, PrivateMixedRationalRunCm.bank,
      SelectedRationalRootsCm.bank, arithmeticBank, ReachedSignedEvaluatorCm.header, metadata, metaT]
  let s4a := Function.update s3 (.inr (.tmp 0)) (.bit false :: TreeIO.tape metaT)
  have hB1 : (Block.copy headerSrcAt (.inr (.tmp 0)) (by nofun)).Exec
      s3 s4a (3 * (TreeIO.width metaT + 1) + 4) := by
    have h := Block.copy_exec headerSrcAt (.inr (.tmp 0)) (by nofun) (m := s3) (s := s4a)
      hHeaderOnS3 (hTmpBlank 0) (by simp [s4a]) (by intro i hi; simp [s4a, hi])
    simpa only [List.length_cons, TreeIO.tape_len] using h
  let s4b := Function.update s4a (.inr (.tmp 0)) (TreeIO.tape metaT)
  have hB2 := popCell_exec (.inr (.tmp 0)) (.bit false) (TreeIO.tape metaT) s4a (by simp [s4a])
  let s4c := Function.update (Function.update s4b (.inr (.tmp 0)) []) (.inr (.tmp 1)) (TreeIO.tape metaT).reverse
  have hB3 : ((flushLink (.inr (.tmp 0)) (.inr (.tmp 1)) (by nofun)).subcall PrivateRowChronologyCm.flush).Exec
      s4b s4c (TreeIO.width metaT + 1) := by
    have h := flushLink_exec (.inr (.tmp 0)) (.inr (.tmp 1)) (by nofun) s4b
      (TreeIO.tape metaT).reverse [] (by simp [s4b]) (by simp [s4b, s4a, hTmpBlank 1])
    simpa only [List.append_nil, List.length_reverse, TreeIO.tape_len] using h
  let s4d := Function.update (Function.update s4c (.inr (.tmp 1)) []) (.inr (.tmp 2)) (TreeIO.tape metaT)
  have hB4 : ((flushLink (.inr (.tmp 1)) (.inr (.tmp 2)) (by nofun)).subcall PrivateRowChronologyCm.flush).Exec
      s4c s4d (TreeIO.width metaT + 1) := by
    have h := flushLink_exec (.inr (.tmp 1)) (.inr (.tmp 2)) (by nofun) s4c
      (TreeIO.tape metaT) [] (by simp [s4c]) (by simp [s4c, s4b, s4a, hTmpBlank 2])
    simpa only [List.append_nil, TreeIO.tape_len] using h
  have hCtxW0 : s4d (.inr (.walk .ctx)) = TreeIO.tape (num w0) := by
    simp only [s4d, s4c, s4b, s4a,
      Function.update_of_ne (by nofun : (Sum.inr (.walk .ctx) : Full) ≠ .inr (.tmp 2)),
      Function.update_of_ne (by nofun : (Sum.inr (.walk .ctx) : Full) ≠ .inr (.tmp 1)),
      Function.update_of_ne (by nofun : (Sum.inr (.walk .ctx) : Full) ≠ .inr (.tmp 0))]
    exact ExpandedRadixRecoveryCm.overlay_at walkLink s3a _ (i := .ctx) rfl
  let s4e := Function.update (Function.update s4d (.inr (.walk .ctx)) []) (.inr (.tmp 1))
    (TreeIO.tape (num w0)).reverse
  have hB5 : ((flushLink (.inr (.walk .ctx)) (.inr (.tmp 1)) (by nofun)).subcall PrivateRowChronologyCm.flush).Exec
      s4d s4e (TreeIO.width (num w0) + 1) := by
    have h := flushLink_exec (.inr (.walk .ctx)) (.inr (.tmp 1)) (by nofun) s4d
      (TreeIO.tape (num w0)).reverse [] (by simp [hCtxW0]) (by simp [s4d])
    simpa only [List.append_nil, List.length_reverse, TreeIO.tape_len] using h
  let s4f := Function.update (Function.update s4e (.inr (.tmp 1)) []) (.inr (.tmp 2))
    (TreeIO.tape (num w0) ++ TreeIO.tape metaT)
  have hB6 : ((flushLink (.inr (.tmp 1)) (.inr (.tmp 2)) (by nofun)).subcall PrivateRowChronologyCm.flush).Exec
      s4e s4f (TreeIO.width (num w0) + 1) := by
    have h := flushLink_exec (.inr (.tmp 1)) (.inr (.tmp 2)) (by nofun) s4e
      (TreeIO.tape (num w0)) (TreeIO.tape metaT) (by simp [s4e])
      (by simp [s4e, s4d])
    simpa only [TreeIO.tape_len] using h
  let s4g := Function.update s4f (.inr (.tmp 2)) (TreeIO.tape ctx2)
  have hB7 : (pushCell (.inr (.tmp 2)) (.bit false)).Exec s4f s4g 1 := by
    have h := pushCell_exec (.inr (.tmp 2)) (.bit false) s4f
    have hEq : Cell.bit false :: s4f (.inr (.tmp 2)) = TreeIO.tape ctx2 := by
      simp [s4f, ctx2, TreeIO.tape, TreeIO.word, bits]
    simpa only [hEq] using h
  let s4 := Function.update (Function.update s4g (.inr (.tmp 2)) []) (.inr (.walk .ctx)) (TreeIO.tape ctx2)
  have hB8 : (Block.move (.inr (.tmp 2)) (.inr (.walk .ctx)) (by nofun)).Exec
      s4g s4 (4 * TreeIO.width ctx2 + 7) := by
    have h := Block.move_exec (.inr (.tmp 2)) (.inr (.walk .ctx)) (by nofun) (m := s4g) (s := s4)
      (a := TreeIO.tape ctx2) (by simp [s4g]) (by simp [s4g, s4f, s4e]) (by simp [s4])
      (by simp [s4]) (by intro i h1 h2; simp [s4, h1, h2])
    simpa only [TreeIO.tape_len] using h
  have hStep4 : stepBuildCtx2.Exec s3 s4 _ :=
    ((((((hB1.seq hB2).seq hB3).seq hB4).seq hB5).seq hB6).seq hB7).seq hB8
  -- Step 5: `stepRadixAndStrip`
  have hW0LeW : w0 ≤ W := foldKeyWidth_le_max 0 xs W (Nat.zero_le W) hXsKeyW
  let M2 := keyPriceLinear N.size k.size C W + TreeIO.width ctx2 + E +
    700 * (N.size + W) + 20 * W * W + 1500
  have hRadixRounds : Walk.Rounds radixEmitCode M2 (batch entryTree xs) ctx2
      (BitTape.input w0 (xs.map (enrichedRow F))) ctx2 xs.length := by
    have hAux : ∀ ls : List Entry,
        (∀ e ∈ ls, (code e.1).size ≤ w0 ∧ e.2.natAbs.size ≤ W ∧ TreeIO.width (entryTree e) ≤ E) →
        Walk.Rounds radixEmitCode M2 (batch entryTree ls) ctx2
          (BitTape.input w0 (ls.map (enrichedRow F))) ctx2 ls.length := by
      intro ls hls
      induction ls with
      | nil => exact .stop _
      | cons e ls ih =>
        obtain ⟨hK, hEx, hEn⟩ := hls e List.mem_cons_self
        have hStep := radixEmit_step F f pos ready p.budget w0 W E e hW0LeW hK hEx hEn
        have hRest := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        simpa only [batch, BitTape.input, BitTape.block, BitTape.incoming, List.map_cons,
          List.flatMap_cons, List.length_cons] using Walk.Rounds.step hStep hRest
    exact hAux xs (fun e he => ⟨code_size_le_foldKeyWidth 0 xs e he, hXsExpW e he, hXsEntryW e he⟩)
  let radixIn := BitTape.input w0 (xs.map (enrichedRow F))
  let s5a := ExpandedRadixRecoveryCm.overlay walkLink s4 (Walk.place radixIn ctx2 [])
  have hWalkS4 : ∀ i : Walk.Port, s4 (.inr (.walk i)) = Walk.place (batch entryTree xs) ctx2 [] i := by
    intro i; cases i
    · simp only [s4, s4g, s4f, s4e, s4d, s4c, s4b, s4a,
        Function.update_of_ne (by nofun : (Sum.inr (.walk .src) : Full) ≠ .inr (.walk .ctx)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .src) : Full) ≠ .inr (.tmp 2)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .src) : Full) ≠ .inr (.tmp 1)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .src) : Full) ≠ .inr (.tmp 0))]
      exact ExpandedRadixRecoveryCm.overlay_at walkLink s3a _ (i := .src) rfl
    · simp [s4, Walk.place, Walk.bank]
    · simp only [s4, s4g, s4f, s4e, s4d, s4c, s4b, s4a,
        Function.update_of_ne (by nofun : (Sum.inr (.walk .out) : Full) ≠ .inr (.walk .ctx)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .out) : Full) ≠ .inr (.tmp 2)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .out) : Full) ≠ .inr (.tmp 1)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .out) : Full) ≠ .inr (.tmp 0))]
      exact ExpandedRadixRecoveryCm.overlay_at walkLink s3a _ (i := .out) rfl
    · simp only [s4, s4g, s4f, s4e, s4d, s4c, s4b, s4a,
        Function.update_of_ne (by nofun : (Sum.inr (.walk .tmp) : Full) ≠ .inr (.walk .ctx)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .tmp) : Full) ≠ .inr (.tmp 2)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .tmp) : Full) ≠ .inr (.tmp 1)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .tmp) : Full) ≠ .inr (.tmp 0))]
      exact ExpandedRadixRecoveryCm.overlay_at walkLink s3a _ (i := .tmp) rfl
    · simp only [s4, s4g, s4f, s4e, s4d, s4c, s4b, s4a,
        Function.update_of_ne (by nofun : (Sum.inr (.walk .flag) : Full) ≠ .inr (.walk .ctx)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .flag) : Full) ≠ .inr (.tmp 2)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .flag) : Full) ≠ .inr (.tmp 1)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .flag) : Full) ≠ .inr (.tmp 0))]
      exact ExpandedRadixRecoveryCm.overlay_at walkLink s3a _ (i := .flag) rfl
  have hR1 : (walkLink.subcall (Walk.block radixEmitCode)).Exec s4 s5a
      (Walk.price radixEmitCode M2 xs.length) :=
    ExpandedRadixRecoveryCm.sub walkLink (fun i => .inr (.walk i)) (fun _ => rfl)
      (Walk.Rounds.exec hRadixRounds) (fun i => (hWalkS4 i).symm)
  have hRadixBlank : ∀ i : StableRadix.Stack, s5a (.inr (.radix i)) = [] := by
    intro i
    dsimp only [s5a]
    rw [ExpandedRadixRecoveryCm.overlay_off walkLink s4 _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s4, s4g, s4f, s4e, s4d, s4c, s4b, s4a,
      Function.update_of_ne (by nofun : (Sum.inr (.radix i) : Full) ≠ .inr (.walk .ctx)),
      Function.update_of_ne (by nofun : (Sum.inr (.radix i) : Full) ≠ .inr (.tmp 2)),
      Function.update_of_ne (by nofun : (Sum.inr (.radix i) : Full) ≠ .inr (.tmp 1)),
      Function.update_of_ne (by nofun : (Sum.inr (.radix i) : Full) ≠ .inr (.tmp 0))]
    dsimp only [s3]
    rw [ExpandedRadixRecoveryCm.overlay_off walkLink s3a _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s3a, s2,
      Function.update_of_ne (by nofun : (Sum.inr (.radix i) : Full) ≠ .inr (.walk .ctx)),
      Function.update_of_ne (by nofun : (Sum.inr (.radix i) : Full) ≠ .inr (.walk .src)),
      Function.update_of_ne (by nofun : (Sum.inr (.radix i) : Full) ≠ .inr (.dec .out))]
    dsimp only [s2b]
    rw [ExpandedRadixRecoveryCm.overlay_off decLink s2a _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s2a,
      Function.update_of_ne (by nofun : (Sum.inr (.radix i) : Full) ≠ .inr (.dec .source)),
      Function.update_of_ne (by nofun : (Sum.inr (.radix i) : Full) ≠ .inr (.pick none))]
    dsimp only [s1]
    rw [ExpandedRadixRecoveryCm.overlay_off pickLink s1c pickOut
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp [s1c, s1b, s1a, s0, Block.fill]
  let s5b := Function.update (Function.update s5a (.inr (.walk .src)) []) (.inr (.radix .src)) radixIn
  have hR2 : (Block.move (.inr (.walk .src)) (.inr (.radix .src)) (by nofun)).Exec
      s5a s5b (4 * radixIn.length + 7) :=
    Block.move_exec _ _ (by nofun)
      (ExpandedRadixRecoveryCm.overlay_at walkLink s4 _ (i := .src) rfl)
      (hRadixBlank .src) (by simp [s5b]) (by simp [s5b]) (by intro i h1 h2; simp [s5b, h1, h2])
  have hRadixSorted : BitTape.radix w0 (xs.map (enrichedRow F)) = sortedXs.map (enrichedRow F) := by
    rw [BitTape.radix_eq_mergeSort]
    · unfold sortedXs LiteralPublicRational.sorted
      exact (List.map_mergeSort (f := enrichedRow F) (s := fun a b : BitTape.Row => decide (a.1 ≤ b.1))
        (by intros; rfl)).symm
    · intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      have hSz : (code e.1).size ≤ w0 := code_size_le_foldKeyWidth 0 xs e he
      exact (Nat.lt_size_self (code e.1)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hSz)
  let radixOut := BitTape.output w0 (sortedXs.map (enrichedRow F))
  let s5c := ExpandedRadixRecoveryCm.overlay radixLink s5b (StableRadix.store radixOut [] [])
  have hR3 : (radixLink.subcall radixBlock).Exec s5b s5c (w0 * (3 * radixIn.length + 3) + 1) := by
    have hRun : radixBlock.Exec (StableRadix.store radixIn [] []) (StableRadix.store radixOut [] [])
        (w0 * (3 * radixIn.length + 3) + 1) := by
      have h := StableRadix.runs_sharp w0 (xs.map (enrichedRow F))
      rw [hRadixSorted] at h
      exact (Sweep.identity StableRadix.Stack).invoke StableRadix.stopped h (fun _ => rfl) (fun _ => rfl)
        (by intro _ h'; cases h')
    apply ExpandedRadixRecoveryCm.sub radixLink (fun i => .inr (.radix i)) (fun _ => rfl) hRun
    intro i; cases i
    · simp [s5b, StableRadix.store]
    · simp only [s5b, StableRadix.store,
        Function.update_of_ne (by nofun : (Sum.inr (.radix .zero) : Full) ≠ .inr (.radix .src)),
        Function.update_of_ne (by nofun : (Sum.inr (.radix .zero) : Full) ≠ .inr (.walk .src))]
      exact (hRadixBlank .zero).symm
    · simp only [s5b, StableRadix.store,
        Function.update_of_ne (by nofun : (Sum.inr (.radix .one) : Full) ≠ .inr (.radix .src)),
        Function.update_of_ne (by nofun : (Sum.inr (.radix .one) : Full) ≠ .inr (.walk .src))]
      exact (hRadixBlank .one).symm
  have hStripBlank : ∀ i : DecodeTape, s5c (.inr (.strip i)) = [] := by
    intro i
    dsimp only [s5c]
    rw [ExpandedRadixRecoveryCm.overlay_off radixLink s5b _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s5b,
      Function.update_of_ne (by nofun : (Sum.inr (.strip i) : Full) ≠ .inr (.radix .src)),
      Function.update_of_ne (by nofun : (Sum.inr (.strip i) : Full) ≠ .inr (.walk .src))]
    dsimp only [s5a]
    rw [ExpandedRadixRecoveryCm.overlay_off walkLink s4 _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s4, s4g, s4f, s4e, s4d, s4c, s4b, s4a,
      Function.update_of_ne (by nofun : (Sum.inr (.strip i) : Full) ≠ .inr (.walk .ctx)),
      Function.update_of_ne (by nofun : (Sum.inr (.strip i) : Full) ≠ .inr (.tmp 2)),
      Function.update_of_ne (by nofun : (Sum.inr (.strip i) : Full) ≠ .inr (.tmp 1)),
      Function.update_of_ne (by nofun : (Sum.inr (.strip i) : Full) ≠ .inr (.tmp 0))]
    dsimp only [s3]
    rw [ExpandedRadixRecoveryCm.overlay_off walkLink s3a _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s3a, s2,
      Function.update_of_ne (by nofun : (Sum.inr (.strip i) : Full) ≠ .inr (.walk .ctx)),
      Function.update_of_ne (by nofun : (Sum.inr (.strip i) : Full) ≠ .inr (.walk .src)),
      Function.update_of_ne (by nofun : (Sum.inr (.strip i) : Full) ≠ .inr (.dec .out))]
    dsimp only [s2b]
    rw [ExpandedRadixRecoveryCm.overlay_off decLink s2a _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s2a,
      Function.update_of_ne (by nofun : (Sum.inr (.strip i) : Full) ≠ .inr (.dec .source)),
      Function.update_of_ne (by nofun : (Sum.inr (.strip i) : Full) ≠ .inr (.pick none))]
    dsimp only [s1]
    rw [ExpandedRadixRecoveryCm.overlay_off pickLink s1c pickOut
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp [s1c, s1b, s1a, s0, Block.fill]
  let s5d := Function.update (Function.update s5c (.inr (.radix .src)) []) (.inr (.strip .source)) radixOut
  have hR4 : (Block.move (.inr (.radix .src)) (.inr (.strip .source)) (by nofun)).Exec
      s5c s5d (4 * radixOut.length + 7) :=
    Block.move_exec _ _ (by nofun)
      (ExpandedRadixRecoveryCm.overlay_at radixLink s5b _ (i := .src) rfl)
      (hStripBlank .source) (by simp [s5d]) (by simp [s5d]) (by intro i h1 h2; simp [s5d, h1, h2])
  let sortedPairs := sortedXs.map fun (e : Entry) => (LiteralPublicRational.code e.1, enriched F e)
  let strippedStream := batch id (sortedPairs.map Prod.snd) ++ Packing.segment .nil
  let s5e := ExpandedRadixRecoveryCm.overlay stripLink s5d (decBank [] [] strippedStream)
  have hR5 : (stripLink.subcall stripBlock).Exec s5d s5e (stripPrice w0 (sortedPairs.map Prod.snd)) := by
    have hMapEq : sortedPairs.map (fun p => (p.1, TreeIO.word p.2)) = sortedXs.map (enrichedRow F) := by
      simp [sortedPairs, enrichedRow, List.map_map, Function.comp_def]
    have hSt := strip_exec w0 sortedPairs
    rw [hMapEq] at hSt
    apply ExpandedRadixRecoveryCm.sub stripLink (fun i => .inr (.strip i)) (fun _ => rfl) hSt
    intro i; cases i
    · simp [s5d, decBank, radixOut]
    · simp only [s5d, decBank,
        Function.update_of_ne (by nofun : (Sum.inr (.strip .reverse) : Full) ≠ .inr (.strip .source)),
        Function.update_of_ne (by nofun : (Sum.inr (.strip .reverse) : Full) ≠ .inr (.radix .src))]
      exact (hStripBlank .reverse).symm
    · simp only [s5d, decBank,
        Function.update_of_ne (by nofun : (Sum.inr (.strip .out) : Full) ≠ .inr (.strip .source)),
        Function.update_of_ne (by nofun : (Sum.inr (.strip .out) : Full) ≠ .inr (.radix .src))]
      exact (hStripBlank .out).symm
  let s5 := Function.update (Function.update s5e (.inr (.strip .out)) []) (.inr (.walk .src)) strippedStream
  have hWalkSrcBlank : s5e (.inr (.walk .src)) = [] := by
    dsimp only [s5e]
    rw [ExpandedRadixRecoveryCm.overlay_off stripLink s5d _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s5d,
      Function.update_of_ne (by nofun : (Sum.inr (.walk .src) : Full) ≠ .inr (.strip .source)),
      Function.update_of_ne (by nofun : (Sum.inr (.walk .src) : Full) ≠ .inr (.radix .src))]
    dsimp only [s5c]
    rw [ExpandedRadixRecoveryCm.overlay_off radixLink s5b _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp [s5b]
  have hR6 : (Block.move (.inr (.strip .out)) (.inr (.walk .src)) (by nofun)).Exec
      s5e s5 (4 * strippedStream.length + 7) :=
    Block.move_exec _ _ (by nofun)
      (ExpandedRadixRecoveryCm.overlay_at stripLink s5d _ (i := .out) rfl)
      hWalkSrcBlank (by simp [s5]) (by simp [s5]) (by intro i h1 h2; simp [s5, h1, h2])
  have hStep5 : stepRadixAndStrip.Exec s4 s5 _ :=
    ((((hR1.seq hR2).seq hR3).seq hR4).seq hR5).seq hR6
  -- Step 6: `stepFold`
  have hWalkOtherS5 : ∀ i : Walk.Port, i ≠ .src → s5 (.inr (.walk i)) = Walk.place radixIn ctx2 [] i := by
    intro i hi
    simp only [s5,
      Function.update_of_ne (show (Sum.inr (.walk i) : Full) ≠ .inr (.walk .src) by intro h; exact hi (by cases h; rfl)),
      Function.update_of_ne (by nofun : (Sum.inr (.walk i) : Full) ≠ .inr (.strip .out))]
    dsimp only [s5e]
    rw [ExpandedRadixRecoveryCm.overlay_off stripLink s5d _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s5d,
      Function.update_of_ne (by nofun : (Sum.inr (.walk i) : Full) ≠ .inr (.strip .source)),
      Function.update_of_ne (by nofun : (Sum.inr (.walk i) : Full) ≠ .inr (.radix .src))]
    dsimp only [s5c]
    rw [ExpandedRadixRecoveryCm.overlay_off radixLink s5b _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s5b,
      Function.update_of_ne (by nofun : (Sum.inr (.walk i) : Full) ≠ .inr (.radix .src)),
      Function.update_of_ne (show (Sum.inr (.walk i) : Full) ≠ .inr (.walk .src) by intro h; exact hi (by cases h; rfl))]
    exact ExpandedRadixRecoveryCm.overlay_at walkLink s4 _ (i := i) rfl
  have hTmp01S5 : s5 (.inr (.tmp 0)) = [] ∧ s5 (.inr (.tmp 1)) = [] := by
    have hOne : ∀ t : Fin 3, t = 0 ∨ t = 1 → s5 (.inr (.tmp t)) = [] := by
      intro t ht
      simp only [s5,
        Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.walk .src)),
        Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.strip .out))]
      dsimp only [s5e]
      rw [ExpandedRadixRecoveryCm.overlay_off stripLink s5d _
        (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
      simp only [s5d,
        Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.strip .source)),
        Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.radix .src))]
      dsimp only [s5c]
      rw [ExpandedRadixRecoveryCm.overlay_off radixLink s5b _
        (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
      simp only [s5b,
        Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.radix .src)),
        Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.walk .src))]
      dsimp only [s5a]
      rw [ExpandedRadixRecoveryCm.overlay_off walkLink s4 _
        (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
      rcases ht with rfl | rfl
      · simp [s4, s4g, s4f, s4e, s4d, s4c]
      · simp [s4, s4g, s4f]
    exact ⟨hOne 0 (Or.inl rfl), hOne 1 (Or.inr rfl)⟩
  let s6a := Function.update s5 (.inr (.walk .flag)) [.bit true]
  have hF1 : (pushCell (.inr (.walk .flag)) (.bit true)).Exec s5 s6a 1 := by
    have h := pushCell_exec (.inr (.walk .flag)) (.bit true) s5
    simpa only [hWalkOtherS5 .flag (by nofun), Walk.place, Walk.bank] using h
  let initStTree := foldStateTree (N := N) (.row 1) none
  let s6b := Function.update (Function.update s6a (.inr (.walk .ctx)) (TreeIO.tape initStTree))
    (.inr (.walk .flag)) []
  have hInitBill := TreeIO.one (initFold_call pos w0 p.budget k f)
  have hF2 : (walkPairLink.subcall (TreeIO.body initFoldCode)).Exec s6a s6b
      (TreeIO.bill initFoldCode ctx2 initStTree false (BitYArithmetic.divCost 1 N + 80)) := by
    apply walkPairLink.subrun hInitBill
    · intro q; cases q
      · exact (hWalkOtherS5 .ctx (by nofun)).symm
      · exact hTmp01S5.1.symm
      · exact hTmp01S5.2.symm
      · simp [s6a, walkPairLink, Link.get, TreeIO.state, Pair.setup, Compact.bin, BitTape.bits]; rfl
    · intro q; cases q
      · simp [s6b, walkPairLink, Link.get, TreeIO.state, Pair.setup]; rfl
      · simp [s6b, s6a, walkPairLink, Link.get, TreeIO.state, Pair.setup, hTmp01S5.1]
      · simp [s6b, s6a, walkPairLink, Link.get, TreeIO.state, Pair.setup, hTmp01S5.2]
      · simp [s6b, walkPairLink, Link.get, TreeIO.state, Pair.setup, Compact.bin, BitTape.bits]
    · intro q hq
      rcases q with _|(_|_|w|_|_|t)
      · rfl
      · rfl
      · rfl
      · cases w <;> first | rfl | cases hq
      · rfl
      · rfl
      · rfl
  -- Pass 3 `Walk.Rounds` over `sortedXs ++ [none]`
  let M3 := applyOneWork N.size W + 400 * (N.size + W) + 500
  have hPermSorted : sortedXs.Perm xs := LiteralPublicRational.sorted_perm xs
  have hSortedMass : exponentMass sortedXs < 2 ^ W := by
    rw [BitPublicRationalReserve.sorted_mass]
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) fits.mass)
  have hSortedKey : ∀ e ∈ sortedXs, (code e.1).size ≤ W := fun e he =>
    hXsKeyW e (hPermSorted.subset he)
  let seqOpt : List (Option (ℕ × ZMod N × ℤ)) :=
    (sortedXs.map fun (e : Entry) => some (code e.1, F.keyResidue e.1, e.2)) ++ [none]
  have hStrippedEq : strippedStream = batch curTree seqOpt := by
    simp only [strippedStream, seqOpt, sortedPairs, batch, List.flatMap_append, List.flatMap_map,
      List.map_map, List.flatMap_cons, List.flatMap_nil, List.append_nil, Function.comp_def,
      id_eq, curTree, enriched]
  have hFinalOutcome : (seqOpt.foldl (fun st nxt => streamStep st.1 st.2 nxt) (.row 1, none)) =
      (y.1, none) := by
    have h1 := streamStep_all_eq F.keyResidue sortedXs
    have h2 : y.1 = LiteralPublicRationalEval.fold F.keyResidue (combine sortedXs) 1 := by
      unfold y eval ReachedSignedEvaluatorCm.outcome
      rw [BitPublicBackendClock.rational_value p.budget pos F.keyResidue xs]
      rfl
    simpa only [seqOpt, ← h2] using h1
  have hFoldRounds : Walk.Rounds foldStepCode M3 (batch curTree seqOpt) initStTree []
      (foldStateTree y.1 none) seqOpt.length := by
    have hAux : ∀ (ls : List (Option (ℕ × ZMod N × ℤ))) (acc : Outcome N (ZMod N))
        (cur : Option (ℕ × ZMod N × ℤ)),
        (∀ t, cur = some t → t.1.size ≤ W ∧ t.2.2.natAbs.size ≤ W) →
        (∀ o ∈ ls, ∀ t, o = some t → t.1.size ≤ W ∧ t.2.2.natAbs.size ≤ W) →
        (∀ i (hi : i < ls.length) (t1 t2 : ℕ × ZMod N × ℤ),
          ((ls.take i).foldl (fun st nxt => streamStep st.1 st.2 nxt) (acc, cur)).2 = some t1 →
          ls[i] = some t2 → t1.1 = t2.1 →
            (t1.2.2 + t2.2.2).natAbs.size ≤ W) →
        let fin := ls.foldl (fun st nxt => streamStep st.1 st.2 nxt) (acc, cur)
        Walk.Rounds foldStepCode M3 (batch curTree ls) (foldStateTree acc cur) []
          (foldStateTree fin.1 fin.2) ls.length := by
      intro ls
      induction ls with
      | nil => intro acc cur _ _ _; exact .stop _
      | cons o ls ih =>
        intro acc cur hCur hLs hSum
        have hO : ∀ t, o = some t → t.1.size ≤ W ∧ t.2.2.natAbs.size ≤ W :=
          hLs o List.mem_cons_self
        have hSum0 : ∀ t1 t2, cur = some t1 → o = some t2 → t1.1 = t2.1 →
            (t1.2.2 + t2.2.2).natAbs.size ≤ W := fun t1 t2 h1 h2 hEq =>
          hSum 0 (Nat.zero_lt_succ _) t1 t2 h1 h2 hEq
        have hStep := foldStep_step big acc cur o W hCur hO hSum0
        let st1 := streamStep acc cur o
        have hSt1Cur : ∀ t, st1.2 = some t → t.1.size ≤ W ∧ t.2.2.natAbs.size ≤ W := by
          intro t ht
          cases cur with
          | none =>
            cases o with
            | none => simp [st1, streamStep] at ht
            | some x => simp only [st1, streamStep, Option.some.injEq] at ht; subst ht; exact hO _ rfl
          | some x =>
            rcases x with ⟨ck, cr, ce⟩
            cases o with
            | none => simp [st1, streamStep] at ht
            | some x' =>
              rcases x' with ⟨nk, nr, ne⟩
              simp only [st1, streamStep] at ht
              by_cases heq : ck = nk
              · rw [ite_true_eq _ _ heq] at ht
                cases ht
                exact ⟨(hCur _ rfl).1, hSum0 _ _ rfl rfl heq⟩
              · rw [ite_false_eq _ _ heq] at ht
                cases ht
                exact hO _ rfl
        have hTail := ih st1.1 st1.2 hSt1Cur
          (fun x hx => hLs x (List.mem_cons_of_mem _ hx))
          (fun i hi t1 t2 ht1 ht2 hEq =>
            hSum (i + 1) (Nat.succ_lt_succ hi) t1 t2 ht1 ht2 hEq)
        simpa only [batch, List.flatMap_cons, List.nil_append, List.foldl_cons, List.length_cons] using
          Walk.Rounds.step hStep hTail
    have hAll := hAux seqOpt (.row 1) none (by intro _ h; cases h)
      (by
        intro o ho t ht
        rcases List.mem_append.mp ho with h1 | h2
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
          cases ht
          exact ⟨hSortedKey e he, hXsExpW e (hPermSorted.subset he)⟩
        · simp at h2; subst h2; cases ht)
      (by
        intro i hi t1 t2 ht1 ht2 hEq
        have hBnd := streamStep_cur_bound F.keyResidue sortedXs (2 ^ W - 1)
          (by omega) (.row 1) none (by intro _ h; cases h) (i + 1)
        have hTakeSucc : seqOpt.take (i + 1) = seqOpt.take i ++ [seqOpt[i]] :=
          List.take_succ_eq_append_getElem hi
        simp only [seqOpt] at hTakeSucc hBnd ht1 ht2
        rw [hTakeSucc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hBnd
        change ∀ t, (streamStep _ _ _).2 = some t → t.2.2.natAbs ≤ 2 ^ W - 1 at hBnd
        rw [ht1, ht2] at hBnd
        have hStEq : streamStep (((((sortedXs.map fun (e : Entry) => some (code e.1, F.keyResidue e.1, e.2)) ++ [none]).take i).foldl
            (fun st nxt => streamStep st.1 st.2 nxt) (.row 1, none)).1) (some t1) (some t2) =
            ( (((((sortedXs.map fun (e : Entry) => some (code e.1, F.keyResidue e.1, e.2)) ++ [none]).take i).foldl
              (fun st nxt => streamStep st.1 st.2 nxt) (.row 1, none)).1),
              some (t1.1, t1.2.1, t1.2.2 + t2.2.2)) := by
          rcases t1 with ⟨k1, r1, e1⟩
          rcases t2 with ⟨k2, r2, e2⟩
          dsimp only at hEq
          simp only [streamStep]
          rw [ite_true_eq _ _ hEq]
        rw [hStEq] at hBnd
        have hLe := hBnd (t1.1, t1.2.1, t1.2.2 + t2.2.2) rfl
        dsimp only at hLe
        exact Nat.size_le.mpr (by omega))
    simpa only [hFinalOutcome, initStTree] using hAll
  let s6 := ExpandedRadixRecoveryCm.overlay walkLink s6b (Walk.place [] (foldStateTree y.1 none) [])
  have hF3 : (walkLink.subcall (Walk.block foldStepCode)).Exec s6b s6
      (Walk.price foldStepCode M3 seqOpt.length) := by
    apply ExpandedRadixRecoveryCm.sub walkLink (fun i => .inr (.walk i)) (fun _ => rfl)
      (Walk.Rounds.exec hFoldRounds)
    intro i; cases i
    · simp [s6b, s6a, s5, Walk.place, Walk.bank, hStrippedEq]
    · simp [s6b, Walk.place, Walk.bank]
    · simp only [s6b, s6a, Walk.place, Walk.bank,
        Function.update_of_ne (by nofun : (Sum.inr (.walk .out) : Full) ≠ .inr (.walk .flag)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .out) : Full) ≠ .inr (.walk .ctx))]
      exact (hWalkOtherS5 .out (by nofun)).symm
    · simp only [s6b, s6a, Walk.place, Walk.bank,
        Function.update_of_ne (by nofun : (Sum.inr (.walk .tmp) : Full) ≠ .inr (.walk .flag)),
        Function.update_of_ne (by nofun : (Sum.inr (.walk .tmp) : Full) ≠ .inr (.walk .ctx))]
      exact (hWalkOtherS5 .tmp (by nofun)).symm
    · simp [s6b, Walk.place, Walk.bank]
  have hStep6 : stepFold.Exec s5 s6 _ := (hF1.seq hF2).seq hF3
  -- Step 7: `stepPublish`
  let s7a := Function.update s6 (.inr (.walk .flag)) [.bit true]
  have hP1 : (pushCell (.inr (.walk .flag)) (.bit true)).Exec s6 s7a 1 := by
    have h := pushCell_exec (.inr (.walk .flag)) (.bit true) s6
    have hBl : s6 (.inr (.walk .flag)) = [] :=
      ExpandedRadixRecoveryCm.overlay_at walkLink s6b _ (i := .flag) rfl
    simpa only [hBl] using h
  let repTree := ReachedRationalPortCm.report y.1 0
  let s7b := Function.update (Function.update s7a (.inr (.walk .ctx)) (TreeIO.tape repTree))
    (.inr (.walk .flag)) [.bit true]
  have hTmp01S6a : s7a (.inr (.tmp 0)) = [] ∧ s7a (.inr (.tmp 1)) = [] := by
    have hOne : ∀ t : Fin 3, t = 0 ∨ t = 1 → s7a (.inr (.tmp t)) = [] := by
      intro t ht
      simp only [s7a, Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.walk .flag))]
      dsimp only [s6]
      rw [ExpandedRadixRecoveryCm.overlay_off walkLink s6b _
        (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
      simp only [s6b, s6a,
        Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.walk .flag)),
        Function.update_of_ne (by nofun : (Sum.inr (.tmp t) : Full) ≠ .inr (.walk .ctx))]
      rcases ht with rfl | rfl
      · exact hTmp01S5.1
      · exact hTmp01S5.2
    exact ⟨hOne 0 (Or.inl rfl), hOne 1 (Or.inr rfl)⟩
  have hP2 : (walkPairLink.subcall (TreeIO.body extractReportCode)).Exec s7a s7b
      (TreeIO.bill extractReportCode (foldStateTree y.1 none) repTree true 20) := by
    apply walkPairLink.subrun (TreeIO.one (extractReport_call y.1))
    · intro q; cases q
      · simp only [s7a, walkPairLink, Link.get, TreeIO.state, Pair.setup,
          Function.update_of_ne (by nofun : (Sum.inr (.walk .ctx) : Full) ≠ .inr (.walk .flag))]
        exact (ExpandedRadixRecoveryCm.overlay_at walkLink s6b
          (Walk.place [] (foldStateTree y.1 none) []) (i := .ctx) rfl).symm
      · exact hTmp01S6a.1.symm
      · exact hTmp01S6a.2.symm
      · simp [s7a, walkPairLink, Link.get, TreeIO.state, Pair.setup, Compact.bin, BitTape.bits]; rfl
    · intro q; cases q
      · simp [s7b, walkPairLink, Link.get, TreeIO.state, Pair.setup]; rfl
      · simp [s7b, walkPairLink, Link.get, TreeIO.state, Pair.setup, hTmp01S6a.1]
      · simp [s7b, walkPairLink, Link.get, TreeIO.state, Pair.setup, hTmp01S6a.2]
      · simp [s7b, walkPairLink, Link.get, TreeIO.state, Pair.setup, Compact.bin, BitTape.bits]; rfl
    · intro q hq
      rcases q with _|(_|_|w|_|_|t)
      · rfl
      · rfl
      · rfl
      · cases w <;> first | rfl | cases hq
      · rfl
      · rfl
      · rfl
  -- Notice NO step so far touched any `.inl p` port of `Full`!
  have hTapeUntouched : ∀ p : Tape, s7b (.inl p) = startTape p := by
    intro p
    simp only [s7b, s7a,
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.walk .flag)),
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.walk .ctx))]
    dsimp only [s6]
    rw [ExpandedRadixRecoveryCm.overlay_off walkLink s6b _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s6b, s6a,
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.walk .flag)),
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.walk .ctx))]
    simp only [s5,
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.walk .src)),
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.strip .out))]
    dsimp only [s5e]
    rw [ExpandedRadixRecoveryCm.overlay_off stripLink s5d _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s5d,
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.strip .source)),
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.radix .src))]
    dsimp only [s5c]
    rw [ExpandedRadixRecoveryCm.overlay_off radixLink s5b _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s5b,
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.radix .src)),
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.walk .src))]
    dsimp only [s5a]
    rw [ExpandedRadixRecoveryCm.overlay_off walkLink s4 _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s4, s4g, s4f, s4e, s4d, s4c, s4b, s4a,
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.walk .ctx)),
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.tmp 2)),
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.tmp 1)),
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.tmp 0))]
    dsimp only [s3]
    rw [ExpandedRadixRecoveryCm.overlay_off walkLink s3a _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s3a, s2,
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.walk .ctx)),
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.walk .src)),
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.dec .out))]
    dsimp only [s2b]
    rw [ExpandedRadixRecoveryCm.overlay_off decLink s2a _
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp only [s2a,
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.dec .source)),
      Function.update_of_ne (by nofun : (Sum.inl p : Full) ≠ .inr (.pick none))]
    dsimp only [s1]
    rw [ExpandedRadixRecoveryCm.overlay_off pickLink s1c pickOut
      (ExpandedRadixRecoveryCm.injection_off _ _ (by intro _; nofun))]
    simp [s1c, s1b, s1a, s0, Block.fill]
  let s7c := Function.update s7b pairXAt []
  have hP3 : (Block.clear pairXAt).Exec s7b s7c 3 := by
    have h := Block.clear_exec pairXAt (m := s7b) (s := s7c) (a := [.bit true])
      (by change s7b (.inl (.inl (.inr (.inr (.inl .x))))) = [.bit true]; rw [hTapeUntouched]; rfl)
      (by simp [s7c]) (by intro i hi; simp [s7c, hi])
    simpa only [List.length_singleton] using h
  let s7 := Function.update (Function.update s7c (.inr (.walk .ctx)) []) pairXAt (TreeIO.tape repTree)
  have hP4 : (Block.move (.inr (.walk .ctx)) pairXAt (by nofun)).Exec
      s7c s7 (4 * TreeIO.width repTree + 7) := by
    have h := Block.move_exec (.inr (.walk .ctx)) pairXAt (by nofun) (m := s7c) (s := s7)
      (a := TreeIO.tape repTree)
      (by simp [s7c, s7b, pairXAt]) (by simp [s7c]) (by simp [s7, pairXAt])
      (by simp [s7]) (by intro i h1 h2; simp [s7, h1, h2])
    simpa only [TreeIO.tape_len] using h
  have hStep7 : stepPublish.Exec s6 s7 _ := ((hP1.seq hP2).seq hP3).seq hP4
  -- Combine all 7 steps + automatic `Sweep.program keepTape` via `Block.Exec.length`!
  have hWork0 := (((((hStep1.seq hStep2).seq hStep3).seq hStep4).seq hStep5).seq hStep6).seq hStep7
  obtain ⟨wActual, hWork, hwDef⟩ : ∃ wA, workSteps.Exec s0 s7 wA ∧ wA = _ := ⟨_, hWork0, rfl⟩
  have hSweep : (Sweep.program keepTape).Exec s7 (Sweep.retain keepTape s7) (wActual + 1) := by
    apply Sweep.exec keepTape s7 wActual
    intro i hi
    cases i with
    | inl _ => simp [keepTape] at hi
    | inr sc =>
      have hLen := hWork.length (.inr sc)
      simpa only [s0, Block.fill, List.length_nil, Nat.zero_add] using hLen
  let mid : Store Run Cell := Function.update (waiting views head) (.inr (.inr (.inl .x))) (TreeIO.tape repTree)
  have hRetainEq : Sweep.retain keepTape s7 =
      Block.fill Scratch (PrivateMixedRationalResultCm.bank mid (Compact.bin N)) := by
    funext q
    cases q with
    | inr sc => simp [Sweep.retain, keepTape, Block.fill]
    | inl p =>
      simp only [Sweep.retain, keepTape, ite_true, Block.fill]
      cases p with
      | inr u =>
        cases u
        simp only [s7, s7c,
          Function.update_of_ne (by nofun : (Sum.inl (.inr ()) : Full) ≠ pairXAt),
          Function.update_of_ne (by nofun : (Sum.inl (.inr ()) : Full) ≠ .inr (.walk .ctx))]
        rw [hTapeUntouched]
        rfl
      | inl r =>
        by_cases hEq : r = .inr (.inr (.inl .x))
        · subst hEq
          simp [s7, pairXAt, mid, PrivateMixedRationalResultCm.bank]
        · have hNe : (Sum.inl (.inl r) : Full) ≠ pairXAt := fun h => hEq (by cases h; rfl)
          simp only [s7, s7c, Function.update_of_ne hNe,
            Function.update_of_ne (by nofun : (Sum.inl (.inl r) : Full) ≠ .inr (.walk .ctx))]
          rw [hTapeUntouched]
          simp [startTape, mid, hEq, PrivateMixedRationalResultCm.bank]
  rw [hRetainEq] at hSweep
  have hHidden : streamEvalBlock.Exec startTape (PrivateMixedRationalResultCm.bank mid (Compact.bin N))
      (wActual + 1 + (wActual + 1)) :=
    Mount.hide_exec (P := streamEvalInner) (hWork.seq hSweep)
  refine ⟨mid, wActual + 1 + (wActual + 1), hHidden, ?_, ?_, ?_, ?_⟩
  · intro q
    cases q
    · change Function.update (waiting views head) (.inr (.inr (.inl .x))) (TreeIO.tape repTree) (.inr (.inr (.inl .x))) = _
      rw [Function.update_self]; rfl
    · change Function.update (waiting views head) (.inr (.inr (.inl .x))) (TreeIO.tape repTree) (.inr (.inr (.inl .arg))) = _
      rw [Function.update_of_ne (by nofun)]; rfl
    · change Function.update (waiting views head) (.inr (.inr (.inl .x))) (TreeIO.tape repTree) (.inr (.inr (.inl .first))) = _
      rw [Function.update_of_ne (by nofun)]; rfl
    · change Function.update (waiting views head) (.inr (.inr (.inl .x))) (TreeIO.tape repTree) (.inr (.inr (.inl .second))) = _
      rw [Function.update_of_ne (by nofun)]; rfl
  · intro i; rfl
  · intro q; rfl
  · -- Bound `wActual` by the closed-form cap!
    intro hReplyLen
    have hAnsLen : ansCells.length ≤ srcRows.length * (w + 4) := by
      have h1 : ansCells.length = (reply.getD []).length * (w + 4) := by
        simp only [ansCells, Pick.binary_eq, Pick.ticket_length]
      rw [h1]
      exact Nat.mul_le_mul_right (w + 4) (by simpa [srcRows, ReachedSignedRationalArchiveCm.rows] using hReplyLen)
    rw [hwDef]
    have hRowTreeW : ∀ r ∈ selRows, TreeIO.width (ReachedSignedEvaluatorCm.tree r) ≤
        p.rowLength * (E + 1) + 15 := by
      intro r hr
      obtain ⟨es, rfl⟩ := hSelSigned r hr
      have hEsL := (fits.rows (.signed es) hr).2.1
      dsimp only [ReachedSignedEvaluatorCm.entries] at hEsL
      have hList : ∀ ls : List Entry, (∀ e ∈ ls, TreeIO.width (entryTree e) ≤ E) →
          TreeIO.width (listTree entryTree ls) ≤ ls.length * (E + 1) + 1 := by
        intro ls hls
        induction ls with
        | nil => simp [BitYReconstruct.listTree, TreeIO.nil_width]
        | cons e ls ih =>
          have h1 := hls e List.mem_cons_self
          have h2 := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          simp only [BitYReconstruct.listTree, List.foldr_cons, TreeIO.pair_width,
            List.length_cons, Nat.succ_mul] at h2 ⊢
          omega
      have h1 := hList es (fun e he =>
        hXsEntryW e (List.mem_flatMap.mpr ⟨.signed es, hr, he⟩))
      have hMul := Nat.mul_le_mul_right (E + 1) hEsL
      have hb : TreeIO.width (T.bit false) = 1 := rfl
      simp only [ReachedSignedEvaluatorCm.tree, TreeIO.pair_width, hb]
      omega
    have hFragCellsLen : batchTrees.length ≤ srcRows.length * (p.rowLength * (E + 1) + 16) := by
      have h1 : batchTrees.length ≤ selRows.length * (p.rowLength * (E + 1) + 16) := by
        have hAux : ∀ ls : List ReachedSignedEvaluatorCm.Source,
            (∀ r ∈ ls, TreeIO.width (ReachedSignedEvaluatorCm.tree r) ≤ p.rowLength * (E + 1) + 15) →
            (batch ReachedSignedEvaluatorCm.tree ls).length ≤ ls.length * (p.rowLength * (E + 1) + 16) := by
          intro ls hls
          induction ls with
          | nil => simp [batch]
          | cons r ls ih =>
            have h1 := hls r List.mem_cons_self
            have h2 := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
            simp only [batch, List.flatMap_cons, List.length_append, Packing.segment,
              TreeIO.tape_len, List.length_cons, List.length_nil, Nat.succ_mul] at h2 ⊢
            omega
        exact hAux selRows hRowTreeW
      exact h1.trans (Nat.mul_le_mul_right _ hSelLen)
    have hEncCellLen : ∀ cs : List Cell, (MaterializedLedgerDecode.encodePayload cs).length = 3 * cs.length := by
      intro cs
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        have hc : (MaterializedLedgerDecode.encodeCell c).length = 3 := by
          cases c with
          | bit b => cases b <;> rfl
          | _ => rfl
        simp only [MaterializedLedgerDecode.encodePayload, List.flatMap_cons, List.length_append,
          hc, List.length_cons] at ih ⊢
        omega
    have hFramedLen : framedCells.length ≤ srcRows.length * (3 * (p.rowLength * (E + 1) + 16) + 4) := by
      have h1 : framedCells.length ≤ selRows.length * (3 * (p.rowLength * (E + 1) + 16) + 4) := by
        have hAux : ∀ ls : List ReachedSignedEvaluatorCm.Source,
            (∀ r ∈ ls, TreeIO.width (ReachedSignedEvaluatorCm.tree r) ≤ p.rowLength * (E + 1) + 15) →
            (LedgerSelectedRowsCm.framed (ls.map ReachedSignedEvaluatorCm.fragment)).length ≤
              ls.length * (3 * (p.rowLength * (E + 1) + 16) + 4) := by
          intro ls hls
          induction ls with
          | nil => simp [LedgerSelectedRowsCm.framed, MaterializedLedgerDecode.frame, BitTape.input, BitTape.block]
          | cons r ls ih =>
            have h1 := hls r List.mem_cons_self
            have h2 := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, LedgerSelectedRowsCm.framed, MaterializedLedgerDecode.frame,
              BitTape.input, BitTape.block, BitTape.stage, BitTape.pack, BitTape.high, BitTape.low,
              BitTape.digits, BitTape.bits, List.flatMap_cons, List.length_append, List.length_cons,
              List.length_nil, List.length_map, List.reverse_nil, hEncCellLen, ReachedSignedEvaluatorCm.fragment,
              TreeIO.tape_len, Nat.succ_mul] at h2 ⊢
            omega
        exact hAux selRows hRowTreeW
      exact h1.trans (Nat.mul_le_mul_right _ hSelLen)
    have hSelPrice : LedgerSelectedRowsCm.selectionPrice w viewWords reply ≤
        2 * (srcRows.length * (w + 4)) + 2 + 1 +
          Pick.Filter.price srcRows.length srcRows.length viewPayload.length + 1 +
          (srcRows.length * (3 * (p.rowLength * (E + 1) + 16) + 3) +
            srcRows.length * (3 * (p.rowLength * (E + 1) + 16) + 4) + 2) := by
      unfold LedgerSelectedRowsCm.selectionPrice LedgerSelectedRowsCm.price
      rw [hChosenEq]
      have hAns1 : (reply.getD []).length * (w + 4) ≤ srcRows.length * (w + 4) :=
        Nat.mul_le_mul_right (w + 4) (by simpa [srcRows, ReachedSignedRationalArchiveCm.rows] using hReplyLen)
      have hFilt : Pick.Filter.price (reply.getD []).length viewWords.length
          (LedgerSelectedRowsCm.source viewWords).length ≤
          Pick.Filter.price srcRows.length srcRows.length viewPayload.length := by
        unfold Pick.Filter.price
        have hVLen : viewWords.length = srcRows.length := List.length_map _
        have hReplyLe : (reply.getD []).length ≤ srcRows.length := by
          simpa [srcRows, ReachedSignedRationalArchiveCm.rows] using hReplyLen
        rw [hVLen]
        have hSrcEq : LedgerSelectedRowsCm.source viewWords = viewPayload := rfl
        rw [hSrcEq]
        omega
      have hSumEnc : ((selRows.map ReachedSignedEvaluatorCm.fragment).map fun cs =>
            (MaterializedLedgerDecode.encodePayload cs).length + 3).sum ≤
          srcRows.length * (3 * (p.rowLength * (E + 1) + 16) + 3) := by
        have hAux : ∀ ls : List ReachedSignedEvaluatorCm.Source,
            (∀ r ∈ ls, TreeIO.width (ReachedSignedEvaluatorCm.tree r) ≤ p.rowLength * (E + 1) + 15) →
            ((ls.map ReachedSignedEvaluatorCm.fragment).map fun cs =>
              (MaterializedLedgerDecode.encodePayload cs).length + 3).sum ≤
            ls.length * (3 * (p.rowLength * (E + 1) + 16) + 3) := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons r ls ih =>
            have h1 := hls r List.mem_cons_self
            have h2 := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons, hEncCellLen, ReachedSignedEvaluatorCm.fragment,
              List.length_cons, TreeIO.tape_len, Nat.succ_mul] at h2 ⊢
            omega
        exact (hAux selRows hRowTreeW).trans (Nat.mul_le_mul_right _ hSelLen)
      have hFr : (LedgerSelectedRowsCm.framed (selRows.map ReachedSignedEvaluatorCm.fragment)).length ≤ _ :=
        hFramedLen
      omega
    have hUnpackPrice : unpackPrice selRows ≤ srcRows.length * (4 * (p.rowLength * (E + 1) + 15) + 8) + 2 := by
      have hAux : ∀ ls : List ReachedSignedEvaluatorCm.Source,
          (∀ r ∈ ls, TreeIO.width (ReachedSignedEvaluatorCm.tree r) ≤ p.rowLength * (E + 1) + 15) →
          unpackPrice ls ≤ ls.length * (4 * (p.rowLength * (E + 1) + 15) + 8) + 2 := by
        intro ls hls
        induction ls with
        | nil => simp [unpackPrice]
        | cons r ls ih =>
          have h1 := hls r List.mem_cons_self
          have h2 := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          simp only [unpackPrice, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at h2 ⊢
          omega
      exact (hAux selRows hRowTreeW).trans (by have := Nat.mul_le_mul_right (4 * (p.rowLength * (E + 1) + 15) + 8) hSelLen; omega)
    have hWalkMono : ∀ (code : T) (M₁ M₂ n₁ n₂ : ℕ), M₁ ≤ M₂ → n₁ ≤ n₂ →
        Walk.price code M₁ n₁ ≤ Walk.price code M₂ n₂ := by
      intro code M₁ M₂ n₁ n₂ hM hn
      unfold Walk.price Walk.unit TreeIO.cubic TreeIO.gas
      dsimp only
      unfold Arena.segmentCost Boot.price Arena.work Arena.tick Extract.price Arena.price
      gcongr
    have hMetaW : TreeIO.width metaT ≤ 4 * p.budget.size + 4 * N.size + 4 * k.size + TreeIO.width f + 10 := by
      have h1 := width_num p.budget
      have h2 := width_num N
      have h3 := width_num k
      simp only [metaT, TreeIO.pair_width]
      omega
    have hW0NumW : TreeIO.width (num w0) ≤ 4 * W + 1 :=
      (width_num w0).trans (by have := size_le_self w0; omega)
    have hCtx2W : TreeIO.width ctx2 ≤ 4 * W + (4 * p.budget.size + 4 * N.size + 4 * k.size + TreeIO.width f + 10) + 5 := by
      simp only [ctx2, TreeIO.pair_width]
      omega
    have hEnrWAll : ∀ e ∈ xs, TreeIO.width (enriched F e) ≤ 8 * W + 4 * N.size + 15 := by
      intro e he
      have hc := width_num (code e.1)
      have hr := width_residue pos (F.keyResidue e.1)
      have hex := width_integer e.2
      have h1 := hXsKeyW e he
      have h2 := hXsExpW e he
      simp only [enriched, TreeIO.pair_width]
      omega
    have hRadixInLen : radixIn.length ≤ (srcRows.length * p.rowLength) * (W + (8 * W + 4 * N.size + 15) + 3) := by
      have hAux : ∀ ls : List Entry,
          (∀ e ∈ ls, TreeIO.width (enriched F e) ≤ 8 * W + 4 * N.size + 15) →
          (BitTape.input w0 (ls.map (enrichedRow F))).length ≤
            ls.length * (W + (8 * W + 4 * N.size + 15) + 3) := by
        intro ls hls
        induction ls with
        | nil => simp [BitTape.input, BitTape.block]
        | cons e ls ih =>
          have h1 := hls e List.mem_cons_self
          have h2 := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          have hDL : (BitTape.digits (code e.1) 0 w0).length = w0 := by
            have hd : ∀ (k d r : ℕ), (BitTape.digits k d r).length = r := by
              intro k d r; induction r generalizing d with | zero => rfl | succ r ihr => simp [BitTape.digits, ihr]
            exact hd (code e.1) 0 w0
          simp only [BitTape.input, BitTape.block, BitTape.stage, BitTape.pack, BitTape.high,
            BitTape.low, BitTape.digits, enrichedRow, BitTape.bits, List.map_cons, List.flatMap_cons,
            List.length_append, List.length_cons, List.length_nil, List.length_map,
            List.length_reverse, hDL, Nat.succ_mul] at h2 ⊢
          have hWL : (TreeIO.word (enriched F e)).length = TreeIO.width (enriched F e) := rfl
          rw [hWL]
          omega
      exact (hAux xs hEnrWAll).trans (Nat.mul_le_mul_right _ hXsLen)
    have hRadixOutLen : radixOut.length ≤ (srcRows.length * p.rowLength) * (W + (8 * W + 4 * N.size + 15) + 3) := by
      have hAux : ∀ ls : List Entry,
          (∀ e ∈ ls, TreeIO.width (enriched F e) ≤ 8 * W + 4 * N.size + 15) →
          (BitTape.output w0 (ls.map (enrichedRow F))).length ≤
            ls.length * (W + (8 * W + 4 * N.size + 15) + 3) := by
        intro ls hls
        induction ls with
        | nil => simp [BitTape.output, BitTape.block]
        | cons e ls ih =>
          have h1 := hls e List.mem_cons_self
          have h2 := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          have hDL : (BitTape.digits (code e.1) 0 w0).length = w0 := by
            have hd : ∀ (k d r : ℕ), (BitTape.digits k d r).length = r := by
              intro k d r; induction r generalizing d with | zero => rfl | succ r ihr => simp [BitTape.digits, ihr]
            exact hd (code e.1) 0 w0
          simp only [BitTape.output, BitTape.block, BitTape.stage, BitTape.pack, BitTape.high,
            BitTape.low, BitTape.digits, enrichedRow, BitTape.bits, List.map_cons, List.flatMap_cons,
            List.length_append, List.length_cons, List.length_nil, List.length_map,
            List.length_reverse, hDL, Nat.succ_mul] at h2 ⊢
          have hWL : (TreeIO.word (enriched F e)).length = TreeIO.width (enriched F e) := rfl
          rw [hWL]
          omega
      exact (hAux sortedXs (fun e he => hEnrWAll e (hPermSorted.subset he))).trans
        (by rw [hPermSorted.length_eq]; exact Nat.mul_le_mul_right _ hXsLen)
    have hStripPriceLe : stripPrice w0 (sortedPairs.map Prod.snd) ≤
        (srcRows.length * p.rowLength) * (W + 2 * (8 * W + 4 * N.size + 15) + 5) + 6 := by
      have hAux : ∀ ls : List Entry,
          (∀ e ∈ ls, TreeIO.width (enriched F e) ≤ 8 * W + 4 * N.size + 15) →
          stripPrice w0 (ls.map (enriched F)) ≤
            ls.length * (W + 2 * (8 * W + 4 * N.size + 15) + 5) + 6 := by
        intro ls hls
        induction ls with
        | nil => simp [stripPrice]
        | cons e ls ih =>
          have h1 := hls e List.mem_cons_self
          have h2 := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          simp only [stripPrice, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at h2 ⊢
          omega
      have hMapEq : sortedPairs.map Prod.snd = sortedXs.map (enriched F) := by
        simp [sortedPairs, List.map_map, Function.comp_def]
      rw [hMapEq]
      exact (hAux sortedXs (fun e he => hEnrWAll e (hPermSorted.subset he))).trans
        (by rw [hPermSorted.length_eq]; have := Nat.mul_le_mul_right (W + 2 * (8 * W + 4 * N.size + 15) + 5) hXsLen; omega)
    have hStrippedLen : strippedStream.length ≤ (srcRows.length * p.rowLength) * (8 * W + 4 * N.size + 16) + 2 := by
      have hAux : ∀ ls : List Entry,
          (∀ e ∈ ls, TreeIO.width (enriched F e) ≤ 8 * W + 4 * N.size + 15) →
          (batch id (ls.map (enriched F))).length ≤ ls.length * (8 * W + 4 * N.size + 16) := by
        intro ls hls
        induction ls with
        | nil => simp [batch]
        | cons e ls ih =>
          have h1 := hls e List.mem_cons_self
          have h2 := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          simp only [batch, List.map_cons, List.flatMap_cons, List.length_append, Packing.segment,
            TreeIO.tape_len, List.length_cons, List.length_nil, Nat.succ_mul, id_eq] at h2 ⊢
          omega
      have hMapEq : sortedPairs.map Prod.snd = sortedXs.map (enriched F) := by
        simp [sortedPairs, List.map_map, Function.comp_def]
      have hSegNil : (Packing.segment T.nil).length = 2 := by decide
      simp only [strippedStream, List.length_append, hMapEq, hSegNil]
      have h1 : (batch id (sortedXs.map (enriched F))).length ≤
          (srcRows.length * p.rowLength) * (8 * W + 4 * N.size + 16) :=
        (hAux sortedXs (fun e he => hEnrWAll e (hPermSorted.subset he))).trans
          (by rw [hPermSorted.length_eq]; exact Nat.mul_le_mul_right _ hXsLen)
      omega
    have hInitFoldBill : TreeIO.bill initFoldCode ctx2 initStTree false (BitYArithmetic.divCost 1 N + 80) ≤
        TreeIO.cubic initFoldCode
          (40 * (4 * W + (4 * p.budget.size + 4 * N.size + 4 * k.size + TreeIO.width f + 10) + 5) +
            40 * (12 * N.size + 8 * W + 50) + (BitYArithmetic.divCost 1 N + 80) + 40) := by
      apply TreeIO.cubic_bound
      have hInitW : TreeIO.width initStTree ≤ 12 * N.size + 8 * W + 50 := by
        have h1 := width_num N
        have h2 := width_outcomeTree pos (.row 1 : Outcome N (ZMod N))
        have h3 : TreeIO.width (curTree (N := N) none) = 1 := TreeIO.nil_width
        simp only [initStTree, foldStateTree, TreeIO.pair_width]
        omega
      unfold TreeIO.visits
      omega
    have hExtBill : TreeIO.bill extractReportCode (foldStateTree y.1 none) repTree true 20 ≤
        TreeIO.cubic extractReportCode
          (40 * (12 * N.size + 8 * W + 50) + 40 * (4 * N.size + 30) + 60) := by
      apply TreeIO.cubic_bound
      have h1 := width_num N
      have h2 := width_outcomeTree pos y.1
      have h3 : TreeIO.width (curTree (N := N) none) = 1 := TreeIO.nil_width
      have hZ : TreeIO.width (num 0) = 1 := by decide
      have hRepW : TreeIO.width repTree ≤ 4 * N.size + 30 := by
        simp only [repTree, ReachedRationalPortCm.report, BitYReconstruct.runTree, TreeIO.pair_width]
        omega
      have hStW : TreeIO.width (foldStateTree y.1 none) ≤ 12 * N.size + 8 * W + 50 := by
        simp only [foldStateTree, TreeIO.pair_width]
        omega
      unfold TreeIO.visits
      omega
    have hRepW : TreeIO.width repTree ≤ 4 * N.size + 30 := by
      have h2 := width_outcomeTree pos y.1
      have hZ : TreeIO.width (num 0) = 1 := by decide
      simp only [repTree, ReachedRationalPortCm.report, BitYReconstruct.runTree, TreeIO.pair_width]
      omega
    have hWalk1 := hWalkMono flattenCode M1 M1 selRows.length srcRows.length le_rfl hSelLen
    have hWalk2 := hWalkMono radixEmitCode M2
      (keyPriceLinear N.size k.size C W +
        (4 * W + (4 * p.budget.size + 4 * N.size + 4 * k.size + TreeIO.width f + 10) + 5) +
        E + 700 * (N.size + W) + 20 * W * W + 1500)
      xs.length (srcRows.length * p.rowLength) (by omega) hXsLen
    have hSeqLen : seqOpt.length ≤ srcRows.length * p.rowLength + 1 := by
      simp only [seqOpt, List.length_append, List.length_map, List.length_singleton,
        hPermSorted.length_eq]
      omega
    have hWalk3 := hWalkMono foldStepCode M3 M3 seqOpt.length (srcRows.length * p.rowLength + 1)
      le_rfl hSeqLen
    have hSortProd : w0 * (3 * radixIn.length + 3) ≤
        W * (3 * ((srcRows.length * p.rowLength) * (W + (8 * W + 4 * N.size + 15) + 3)) + 3) :=
      Nat.mul_le_mul hW0LeW (by omega)
    have hStatLen : statCells.length = 1 := rfl
    have hAnsCellsLen : ansCells.length ≤ srcRows.length * (w + 4) := hAnsLen
    unfold streamEvalWorkCap
    dsimp only [srcRows, W, E, viewPayload, M1, M3] at *
    have h16 : p.rowLength * (8 * p.width + 4 * p.width + 25 + 1) + 15 + 1 =
        p.rowLength * (8 * p.width + 4 * p.width + 25 + 1) + 16 := by omega
    rw [h16]
    omega

/-- Explicit work-bounded streaming theorem for `PrivateMixedRationalTailCm.block`! -/
theorem reached_fast {N k C : ℕ} (w : ℕ) (p : Caps) (F : Family N k) (f : T)
    (live : Store Live Cell) (rs : List SignedRow) (reply : Pick.Answer)
    (sealed : live PrivateMixedSparsePortCm.recoveryPort = (PostPeelSignedArchiveCm.stream rs).reverse)
    (answer : live PrivateMixedSparsePortCm.answerPort = Validate.binary w reply)
    (status : live PrivateMixedSparsePortCm.statusPort = [.bit reply.isSome])
    (big : 1 < N) (ready : BitYFlag.Ready F f C) (fits : Fit p F rs reply)
    (hReplyLen : (reply.getD []).length ≤ rs.length) :
    let y := eval p F rs reply
    ∃ out paid, block.Exec (start N k p f live) out paid ∧
      paid ≤ rationalTailCap N k C (TreeIO.width f) w p rs ∧
      out PrivateMixedRationalResultCm.valueAt = Pick.Scalar.num N.size (ReachedRationalPortCm.value y.1) ∧
      out PrivateMixedRationalResultCm.tagAt = Compact.bin (ReachedRationalPortCm.tagNumber y.1) ∧
      ∀ i, out (livePort i) = live i := by
  intro y
  let h := ReachedSignedEvaluatorCm.header p.budget N k f
  let views := PrivateMixedRationalViewCm.prepared live rs
  let after := PrivateMixedRationalResultCm.bank (waiting views h) (Compact.bin N)
  have a := viewWire.subrun (PrivateMixedRationalViewCm.reached live rs sealed)
    (m := start N k p f live) (s := after) (fun _ => rfl) (fun _ => rfl)
    (by rintro ((_|_)|u) h'; cases h'; rfl; cases u; rfl)
  obtain ⟨mid, paidStream, hStream, hRep, hLive, hViews, hPaidLe⟩ :=
    streamEval_exec w p F f live rs reply answer status big ready fits
  obtain ⟨out, decode, val, tag, stable⟩ :=
    PrivateMixedRationalResultCm.reached (Nat.zero_lt_of_lt big) mid y.1 0 hRep
  have same (i : Live) : out (livePort i) = live i :=
    (stable (.inl i)).trans (hLive i)
  have hPortLe := rationalPort_price_le (Nat.zero_lt_of_lt big) y.1
  have hPaidStreamLe := hPaidLe hReplyLen
  refine ⟨out, _, (a.seq hStream).seq decode, ?_, val, tag, same⟩
  unfold rationalTailCap
  omega

/-- 100% upstream-compatible `reached` theorem (works for ANY `reply : Pick.Answer`). -/
theorem reached {N k C : ℕ} (w : ℕ) (p : Caps) (F : Family N k) (f : T)
    (live : Store Live Cell) (rs : List SignedRow) (reply : Pick.Answer)
    (sealed : live PrivateMixedSparsePortCm.recoveryPort = (PostPeelSignedArchiveCm.stream rs).reverse)
    (answer : live PrivateMixedSparsePortCm.answerPort = Validate.binary w reply)
    (status : live PrivateMixedSparsePortCm.statusPort = [.bit reply.isSome])
    (big : 1 < N) (ready : BitYFlag.Ready F f C) (fits : Fit p F rs reply) :
    let y := eval p F rs reply
    ∃ out paid, block.Exec (start N k p f live) out paid ∧
      out PrivateMixedRationalResultCm.valueAt = Pick.Scalar.num N.size (ReachedRationalPortCm.value y.1) ∧
      out PrivateMixedRationalResultCm.tagAt = Compact.bin (ReachedRationalPortCm.tagNumber y.1) ∧
      ∀ i, out (livePort i) = live i := by
  intro y
  let h := ReachedSignedEvaluatorCm.header p.budget N k f
  let views := PrivateMixedRationalViewCm.prepared live rs
  let after := PrivateMixedRationalResultCm.bank (waiting views h) (Compact.bin N)
  have a := viewWire.subrun (PrivateMixedRationalViewCm.reached live rs sealed)
    (m := start N k p f live) (s := after) (fun _ => rfl) (fun _ => rfl)
    (by rintro ((_|_)|u) h'; cases h'; rfl; cases u; rfl)
  obtain ⟨mid, paidStream, hStream, hRep, hLive, _, _⟩ :=
    streamEval_exec w p F f live rs reply answer status big ready fits
  obtain ⟨out, decode, val, tag, stable⟩ :=
    PrivateMixedRationalResultCm.reached (Nat.zero_lt_of_lt big) mid y.1 0 hRep
  exact ⟨out, _, (a.seq hStream).seq decode, val, tag, fun i => (stable (.inl i)).trans (hLive i)⟩

/-! ### Section 8. `Rate a` Theorem (`rationalTailCap_rate`) -/

private theorem walk_price_rate_general {X : ℕ → Type} {η b a : ℝ} (p : T)
    {m n : Cost X} (hm : Rate η m) (hn : Rate b n) (ha : b + 3 * η ≤ a) :
    Rate a (fun N x => Walk.price p (m N x) (n N x)) := by
  have hη : 0 ≤ η := hm.sign
  have hb : 0 ≤ b := hn.sign
  have c := Rate.c (X := X)
  have hCubic : Rate (η + (η + η)) (fun N x => TreeIO.cubic p (600 * (m N x + 1))) :=
    TreeIO.cubic_rate p ((c 600).left (hm.add ((c 1).widen hη)))
  have hUnit : Rate (3 * η) (fun N x => Walk.unit p (m N x)) :=
    ((hCubic.widen (by linarith)).add (((c 12).left hm).widen (by linarith))).add
      ((c 6).widen (by linarith))
  have hMain : Rate (b + 3 * η) (fun N x => n N x * (Walk.unit p (m N x) + 2)) :=
    hn.mul (hUnit.add ((c 2).widen (by linarith)))
  have hTail : Rate (b + η) (fun N x => n N x * m N x + 1) :=
    (hn.mul hm).add ((c 1).widen (by linarith))
  have hOne : Rate a (fun _ _ => (1 : ℕ)) := (c 1).widen (by linarith)
  exact (((hMain.widen ha).add hOne).add hOne).add (hTail.widen (by linarith))

theorem rationalTailCap_rate {X : ℕ → Type} {b η a : ℝ}
    {k C fWidth w : Cost X}
    {p : ∀ N, X N → Caps}
    {rs : ∀ N, X N → List SignedRow}
    (hk : Rate 0 (fun N x => (k N x).size))
    (hC : Rate η C)
    (hfW : Rate η fWidth)
    (hw : Rate 0 w)
    (hBud : Rate 0 (fun N x => (p N x).budget.size))
    (hWidth : Rate 0 (fun N x => (p N x).width))
    (hRowLen : Rate 0 (fun N x => (p N x).rowLength))
    (hRows : Rate b (fun N x => (rs N x).length))
    (hViewTotal : Rate a (fun N x => ReachedSignedRationalArchiveCm.total (rs N x)))
    (hViewLen : Rate b (fun N x => (ReachedSignedRationalArchiveCm.payload (rs N x)).length))
    (ha : b + 3 * η ≤ a) :
    Rate a (fun N x => rationalTailCap N (k N x) (C N x) (fWidth N x) (w N x) (p N x) (rs N x)) := by
  have hb : 0 ≤ b := hRows.sign
  have hη : 0 ≤ η := hC.sign
  have haNonneg : 0 ≤ a := by linarith
  have hbLeA : b ≤ a := by linarith
  have hηLeA : η ≤ a := by linarith
  have c := Rate.c (X := X)
  have bits := Rate.bits (X := X)
  have hSrcLen : Rate b (fun N x => (ReachedSignedRationalArchiveCm.rows (rs N x)).length) := by
    simpa only [ReachedSignedRationalArchiveCm.rows, List.length_map] using hRows
  have hMaxEnt : Rate b (fun N x => (ReachedSignedRationalArchiveCm.rows (rs N x)).length * (p N x).rowLength) :=
    hSrcLen.right hRowLen
  have hE : Rate 0 (fun N x => 8 * (p N x).width + 4 * (p N x).width + 25) :=
    (((c 8).left hWidth).add ((c 4).left hWidth)).add (c 25)
  have hAnsLen : Rate b (fun N x => (ReachedSignedRationalArchiveCm.rows (rs N x)).length * (w N x + 4)) :=
    hSrcLen.right (hw.add (c 4))
  have hRowTreeW : Rate 0 (fun N x => (p N x).rowLength * (8 * (p N x).width + 4 * (p N x).width + 25 + 1) + 15) :=
    (hRowLen.left (hE.add (c 1))).add (c 15)
  have hFragCells : Rate b (fun N x =>
      (ReachedSignedRationalArchiveCm.rows (rs N x)).length *
        ((p N x).rowLength * (8 * (p N x).width + 4 * (p N x).width + 25 + 1) + 15 + 1)) :=
    hSrcLen.right (hRowTreeW.add (c 1))
  have hFramed : Rate b (fun N x =>
      (ReachedSignedRationalArchiveCm.rows (rs N x)).length *
        (3 * ((p N x).rowLength * (8 * (p N x).width + 4 * (p N x).width + 25 + 1) + 15 + 1) + 4)) :=
    hSrcLen.right (((c 3).left (hRowTreeW.add (c 1))).add (c 4))
  have hFilt : Rate b (fun N x =>
      Pick.Filter.price (ReachedSignedRationalArchiveCm.rows (rs N x)).length
        (ReachedSignedRationalArchiveCm.rows (rs N x)).length
        (ReachedSignedRationalArchiveCm.payload (rs N x)).length) := by
    unfold Pick.Filter.price
    exact ((((c 2).left hSrcLen).add ((c 5).left hSrcLen)).add ((c 5).left hViewLen)).add ((c 5).widen hb)
  have hSel1 : Rate b (fun N x =>
      3 * (ReachedSignedRationalArchiveCm.payload (rs N x)).length + 4 + 1 +
        (3 * ((ReachedSignedRationalArchiveCm.rows (rs N x)).length * (w N x + 4)) + 4) + 1 + 7 + 1) :=
    ((((((((c 3).left hViewLen).add ((c 4).widen hb)).add ((c 1).widen hb)).add
      (((c 3).left hAnsLen).add ((c 4).widen hb))).add ((c 1).widen hb)).add ((c 7).widen hb)).add ((c 1).widen hb))
  have hSel2 : Rate b (fun N x =>
      2 * ((ReachedSignedRationalArchiveCm.rows (rs N x)).length * (w N x + 4)) + 2 + 1 +
        Pick.Filter.price (ReachedSignedRationalArchiveCm.rows (rs N x)).length
          (ReachedSignedRationalArchiveCm.rows (rs N x)).length
          (ReachedSignedRationalArchiveCm.payload (rs N x)).length + 1 +
        ((ReachedSignedRationalArchiveCm.rows (rs N x)).length *
          (3 * ((p N x).rowLength * (8 * (p N x).width + 4 * (p N x).width + 25 + 1) + 15 + 1) + 3) +
         (ReachedSignedRationalArchiveCm.rows (rs N x)).length *
          (3 * ((p N x).rowLength * (8 * (p N x).width + 4 * (p N x).width + 25 + 1) + 15 + 1) + 4) + 2)) :=
    (((((((c 2).left hAnsLen).add ((c 2).widen hb)).add ((c 1).widen hb)).add hFilt).add ((c 1).widen hb)).add
      (((hSrcLen.right (((c 3).left (hRowTreeW.add (c 1))).add (c 3))).add hFramed).add ((c 2).widen hb)))
  have hCSelect := (hSel1.add hSel2).widen hbLeA
  have hCUnpack :=
    ((((((c 4).left hFramed).add ((c 7).widen hb)).add ((c 1).widen hb)).add
      ((hSrcLen.right (((c 4).left hRowTreeW).add (c 8))).add ((c 2).widen hb))).add ((c 1).widen hb) |>.add
      (((c 4).left hFragCells).add ((c 7).widen hb))).widen hbLeA
  have hM1 : Rate 0 (fun N x =>
      (p N x).rowLength * (40 * (8 * (p N x).width + 4 * (p N x).width + 25) + 120 * (p N x).width + 120) +
        10 * (p N x).width + 60) :=
    ((hRowLen.left ((((c 40).left hE).add ((c 120).left hWidth)).add (c 120))).add ((c 10).left hWidth)).add (c 60)
  have hCFlatten :=
    (((c 1).widen hb).add ((c 1).widen hb) |>.add (Walk.price_rate flattenCode hM1 hSrcLen)).widen hbLeA
  have hMetaW : Rate η (fun N x =>
      4 * (p N x).budget.size + 4 * N.size + 4 * (k N x).size + fWidth N x + 10) :=
    ((((((c 4).left hBud).add ((c 4).left bits)).add ((c 4).left hk)).widen hη).add hfW).add ((c 10).widen hη)
  have hCtx2W : Rate η (fun N x =>
      4 * (p N x).width + (4 * (p N x).budget.size + 4 * N.size + 4 * (k N x).size + fWidth N x + 10) + 5) :=
    ((((c 4).left hWidth).widen hη).add hMetaW).add ((c 5).widen hη)
  have hCCtx2 :=
    let hm1 := hMetaW.add ((c 1).widen hη)
    let hw4 := (((c 4).left hWidth).add (c 2)).widen hη
    let hc := ((((((((((((((c 3).left hm1).add ((c 4).widen hη)).add ((c 1).widen hη)).add ((c 1).widen hη)).add
      ((c 1).widen hη)).add hm1).add ((c 1).widen hη)).add hm1).add ((c 1).widen hη)).add
      hw4).add ((c 1).widen hη)).add hw4).add ((c 1).widen hη)).add ((c 1).widen hη)
    ((hc.add ((c 1).widen hη)).add (((c 4).left hCtx2W).add ((c 7).widen hη))).widen hηLeA
  have hKeyLin : Rate η (fun N x => keyPriceLinear N.size (k N x).size (C N x) (p N x).width) := by
    unfold keyPriceLinear residueBasicCost
    have h1 : Rate η (fun N x => (C N x + (p N x).width + 2) * (159 * N.size + 192)) :=
      ((hC.add (hWidth.widen hη)).add ((c 2).widen hη)).right (((c 159).left bits).add (c 192))
    have h2 : Rate 0 (fun N (_ : X N) => 700 * (N.size + 1) ^ 2) :=
      (c 700).left ((bits.add (c 1)).pow 2)
    exact ((((h1.add (h2.widen hη)).add (hk.widen hη)).add hC).add
      (((c 54).left hWidth).widen hη)).add ((c 280).widen hη)
  have hM2 : Rate η (fun N x =>
      keyPriceLinear N.size (k N x).size (C N x) (p N x).width +
        (4 * (p N x).width + (4 * (p N x).budget.size + 4 * N.size + 4 * (k N x).size + fWidth N x + 10) + 5) +
        (8 * (p N x).width + 4 * (p N x).width + 25) + 700 * (N.size + (p N x).width) +
        20 * (p N x).width * (p N x).width + 1500) :=
    (((((hKeyLin.add hCtx2W).add (hE.widen hη)).add
      (((c 700).left (bits.add hWidth)).widen hη)).add
      ((((c 20).left hWidth).left hWidth).widen hη)).add ((c 1500).widen hη))
  have hCRadixEmit := walk_price_rate_general radixEmitCode hM2 hMaxEnt ha
  have hRadixRow : Rate 0 (fun N x => (p N x).width + (8 * (p N x).width + 4 * N.size + 15) + 3) :=
    (hWidth.add ((((c 8).left hWidth).add ((c 4).left bits)).add (c 15))).add (c 3)
  have hRadixCells : Rate b (fun N x =>
      (ReachedSignedRationalArchiveCm.rows (rs N x)).length * (p N x).rowLength *
        ((p N x).width + (8 * (p N x).width + 4 * N.size + 15) + 3)) :=
    hMaxEnt.right hRadixRow
  have hCRadixSort :=
    let hM := ((c 4).left hRadixCells).add ((c 7).widen hb)
    let hS := ((hWidth.left (((c 3).left hRadixCells).add ((c 3).widen hb))).add ((c 1).widen hb))
    let hSt := (hMaxEnt.right ((hWidth.add (((c 2).left ((((c 8).left hWidth).add ((c 4).left bits)).add (c 15))))).add (c 5))).add ((c 6).widen hb)
    let hMV := ((c 4).left ((hMaxEnt.right ((((c 8).left hWidth).add ((c 4).left bits)).add (c 16))).add ((c 2).widen hb))).add ((c 7).widen hb)
    (((((((hM.add ((c 1).widen hb)).add hS).add ((c 1).widen hb)).add hM).add ((c 1).widen hb)).add
      hSt).add ((c 1).widen hb) |>.add hMV).widen hbLeA
  have hDiv1 : Rate 0 (fun N (_ : X N) => BitYArithmetic.divCost 1 N) := by
    refine ((c 1000).left (bits.add (c 1))).mono (Eventually.of_forall fun N _ => ?_)
    unfold BitYArithmetic.divCost
    have h1 : (1 : ℕ).size = 1 := by decide
    have hmin : min 1 N.size ≤ N.size := min_le_right _ _
    rw [h1]
    omega
  have hInitFold :=
    let hArg : Rate η (fun N x =>
        40 * (4 * (p N x).width + (4 * (p N x).budget.size + 4 * N.size + 4 * (k N x).size + fWidth N x + 10) + 5) +
          40 * (12 * N.size + 8 * (p N x).width + 50) + (BitYArithmetic.divCost 1 N + 80) + 40) :=
      (((((c 40).left hCtx2W).add (((c 40).left ((((c 12).left bits).add ((c 8).left hWidth)).add (c 50))).widen hη)).add
        ((hDiv1.add (c 80)).widen hη)).add ((c 40).widen hη))
    let hCub : Rate (η + (η + η)) _ := TreeIO.cubic_rate initFoldCode hArg
    ((((c 1).widen haNonneg).add ((c 1).widen haNonneg)).add (hCub.widen (by linarith)))
  have hApplyOne : Rate 0 (fun N x => applyOneWork N.size (p N x).width) := by
    have hPow2Sz : Rate 0 (fun N (_ : X N) => (2 ^ N.size).size) := by
      refine (bits.add (c 1)).mono (Eventually.of_forall fun N _ => ?_)
      exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self N.size))
    have hUnit0 : Rate 0 (fun N (_ : X N) => BitPublicModularClock.unitTicks 0 (2 ^ N.size)) := by
      unfold BitPublicModularClock.unitTicks
      exact ((c 32).left ((c 0).add (c 1))).left ((hPow2Sz.add (c 1)).pow 2)
    have hGuardB : Rate 0 (fun N (_ : X N) => (BitPublicFieldPrice.guardPrice 0 (2 ^ N.size)).size) := by
      unfold BitPublicFieldPrice.guardPrice
      exact ((((c 2).left hPow2Sz).add (c 5)).left hUnit0).size
    have hPowB : Rate 0 (fun N x => (BitPublicRationalPrice.powerPrice 0 (2 ^ N.size) ((p N x).width + 2)).size) := by
      unfold BitPublicRationalPrice.powerPrice BitPublicFieldPrice.inversePrice
      have hInv := ((((c 2).left hPow2Sz).add (c 3)).left
        (((c 64).left ((c 0).add (c 1))).left ((hPow2Sz.add (c 1)).pow 4)))
      have hP := ((((c 3).left (hWidth.add (c 2))).add (c 1)).left hUnit0)
      exact (hInv.add hP).size
    have hGL : Rate 0 (fun N (_ : X N) => guardLocal 0 (2 ^ N.size) (BitPublicFieldPrice.guardPrice 0 (2 ^ N.size)).size) := by
      unfold guardLocal guardHeadWork
      have hBase := (((c 0).size.add hPow2Sz).add (c 2)).pow (BitYSeed.exp ModInput.guard_fast)
      exact (((((hBase.add ((c 400).left (hPow2Sz.add (c 5)))).add ((c 400).left hGuardB)).add
        ((c 400).left hPow2Sz)).add ((c 400).left hPow2Sz)).add (c 1000)).mono
          (Eventually.of_forall fun N _ => by omega)
    have hSP : Rate 0 (fun N x => signedPowerWork (N.size + ((p N x).width + 2) +
        (BitPublicRationalPrice.powerPrice 0 (2 ^ N.size) ((p N x).width + 2)).size)) := by
      have hArg := (bits.add (hWidth.add (c 2))).add hPowB
      unfold signedPowerWork
      have h1 := (hArg.add (c 2)).pow (BitYSeed.exp ModInput.inverse_meter_fast)
      have h2 := (hArg.add (c 2)).pow (BitYSeed.exp ModInput.power_meter_fast)
      exact (((h1.add h2).add ((c 200).left (hArg.add (c 5)))).add (c 300)).mono
        (Eventually.of_forall fun N x => by omega)
    have hRes : Rate 0 (fun N (_ : X N) => residueBasicCost N.size) := by
      unfold residueBasicCost
      exact (c 700).left ((bits.add (c 1)).pow 2)
    have hDivW : Rate 0 (fun N x => BitYArithmetic.intDivCost (p N x).width 2) := by
      unfold BitYArithmetic.intDivCost
      exact ((hWidth.add (c 2)).left (((c 160).left (hWidth.add (c 2))).add (c 250))).mono
        (Eventually.of_forall fun N x => by
          have : min (p N x).width 2 ≤ 2 := min_le_right _ _
          nlinarith)
    unfold applyOneWork
    exact (((((hGL.add hSP).add hRes).add hDivW).add hDivW).add ((c 400).left (bits.add hWidth))).add (c 400)
  have hM3 : Rate 0 (fun N x => applyOneWork N.size (p N x).width + 400 * (N.size + (p N x).width) + 500) :=
    (hApplyOne.add ((c 400).left (bits.add hWidth))).add (c 500)
  have hCFold :=
    (hInitFold.add ((c 1).widen haNonneg)).add
      ((Walk.price_rate foldStepCode hM3 (hMaxEnt.add ((c 1).widen hb))).widen hbLeA)
  have hCPublish :=
    let hArg : Rate 0 (fun N x => 40 * (12 * N.size + 8 * (p N x).width + 50) + 40 * (4 * N.size + 30) + 60) :=
      ((((c 40).left ((((c 12).left bits).add ((c 8).left hWidth)).add (c 50))).add
        ((c 40).left (((c 4).left bits).add (c 30)))).add (c 60))
    let hCub : Rate (0 + (0 + 0)) _ := TreeIO.cubic_rate extractReportCode hArg
    let h0 : Rate 0 _ := ((((((c 1).add (c 1)).add (hCub.widen (by norm_num))).add (c 1)).add (c 3)).add (c 1)).add
      (((c 4).left (((c 4).left bits).add (c 30))).add (c 7))
    h0.widen haNonneg
  have hWorkRate : Rate a (fun N x => streamEvalWorkCap N (k N x) (C N x) (fWidth N x) (w N x) (p N x) (rs N x)) :=
    (((((((((((hCSelect.add ((c 1).widen haNonneg)).add hCUnpack).add ((c 1).widen haNonneg)).add
      hCFlatten).add ((c 1).widen haNonneg)).add hCCtx2).add ((c 1).widen haNonneg)).add
      ((hCRadixEmit.add ((c 1).widen haNonneg)).add hCRadixSort)).add ((c 1).widen haNonneg)).add
      hCFold).add ((c 1).widen haNonneg)).add hCPublish
  have hRatPortRate : Rate 0 (fun N (_ : X N) => rationalPortCap N) := by
    unfold rationalPortCap Arena.segmentCost Boot.price Arena.work Arena.tick
      Extract.price Arena.price
    have hTok := ((c 4).left bits).add (c 30)
    have hNSt : Rate 0 (fun N (_ : X N) =>
        (BitXCursor.Heap.mountOps projectCode).length +
          9 * (4 * N.size + 30) + 11 * (0 : ℕ).size + 15 + 12 + 8 +
          (93 * (40 * (4 * N.size + 30) + 45) + 6)) :=
      (((((((c _).add ((c 9).left hTok)).add (c _)).add (c 15)).add (c 12)).add (c 8)).add
        (((c 93).left (((c 40).left hTok).add (c 45))).add (c 6)))
    have hY := c (BitYBatch.pack 0 0).size
    have hHeap := (hTok.add hY).add hNSt
    have hP := (c 100).left ((hHeap.add (c 2)).pow 2)
    have hBoot := (c 12).left (((hTok.add hY).add (c 1)).pow 2)
    have hSeg := (hBoot.add (hNSt.left (hP.add (c 1)))).add (c 5)
    have hExt := (((bits.add (c 2)).add (c 1)).left ((c 20).left hP)).add hNSt
    exact (((((c 3).add (c 1)).add (((c (Pack.price 0 0)).add (c 1)).add ((hSeg.add (c 1)).add hExt))).add
      (c 1)).add (((c 5).left bits).add (c 10))).mono (Eventually.of_forall fun N _ => by
        dsimp only; omega)
  unfold rationalTailCap
  exact (((hViewTotal.add ((c 1).widen haNonneg)).add
    (((c 2).left hWorkRate).add ((c 2).widen haNonneg))).add ((c 1).widen haNonneg)).add
    (hRatPortRate.widen haNonneg)

end PrivateMixedRationalTailCm

#print axioms PrivateMixedRationalTailCm.reached_pair
#print axioms PrivateMixedRationalTailCm.reached_fast
#print axioms PrivateMixedRationalTailCm.reached
#print axioms PrivateMixedRationalTailCm.rationalTailCap_rate
