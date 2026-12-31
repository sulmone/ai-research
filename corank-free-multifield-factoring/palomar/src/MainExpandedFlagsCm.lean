module

public import MainExpandedAtomParityCm
public import ExpandedSignedParityCm
public import BitYSparseMountList
import all BitYSparseMountList

public section

/-! Format every live signed atom from the actual split row, retaining
the split rational stream and using its stamped field's probe metadata. -/
noncomputable section
namespace MainExpandedFlagsCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (frame state)
open NativeMixedLedger (FieldSlot slotID)
open MainTerminalCharacterCm (Source)
open ExpandedSignedSplitCm (SignedAtom signedAtomTree)
open PhysicalSignedPeelingCm (StampedAtom Row)
open Wave3GCRTParityLabels (Column code)
open SparseParityRuns (Entry)
open BitYPrivate (listTree)

set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 2800000

structure Resident where
  book : T
  counts : T
  cost : ℕ

/-- The amount and actual compact vector belong to the field named
by the canonical atom stamp. The count reader uses that same code. -/
structure Mounted (config : Resident) (a : SignedAtom) where
  source : Source
  field : a.1.field = slotID source.field
  book : config.book = source.book
  count : Call config.counts (num a.1.field) (num source.count) config.cost

@[expose] def Mounted.input {config : Resident} {a : SignedAtom} (r : Mounted config a) :
    MainExpandedAtomParityCm.Input :=
  ⟨r.source, a.1, a.2, r.field⟩

inductive Trace (config : Resident) :
    List SignedAtom → List (Entry Column) → ℕ → Prop
  | done : Trace config [] [] 8
  | step {a : SignedAtom} (one : Mounted config a)
      {atoms : List SignedAtom} {rest : List (Entry Column)} {used : ℕ}
      (later : Trace config atoms rest used) :
    Trace config (a::atoms) (MainExpandedAtomParityCm.flags one.input ++ rest)
      (used + config.cost + MainExpandedAtomParityCm.steps one.input +
        22*(MainExpandedAtomParityCm.flags one.input).length + 60)

@[expose] def Resident.tree (r : Resident) := T.pair r.book r.counts

private def loop : T :=
  let here := T.arg.fst
  let count := T.app T.outer.snd here.fst.fst
  let nextInput := here.mk (T.outer.fst.mk count)
  let flags := (T.app (.literal MainExpandedAtomParityCm.program) nextInput).fst.snd
  let rest := T.app .self T.arg.snd
  .branch .arg (.literal .nil) (.app (.lam BitYSparseMount.appendBody) (flags.mk rest))

private theorem vec_eq {X : Type} (encode : X → T) (xs : List X) :
    BitYSparseMount.vec encode xs = listTree encode xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change T.pair (encode x) (BitYSparseMount.vec encode xs) =
      T.pair (encode x) (listTree encode xs)
    rw [ih]

private theorem append_flags (a b : List (Entry Column)) (ρ : T) :
    Within BitYSparseMount.appendBody
      (frame BitYSparseMount.appendBody (.pair (BitYFlag.pack code a) (BitYFlag.pack code b)) ρ)
      (BitYFlag.pack code (a++b)) (22*a.length + 8) := by
  have run := BitYSparseMount.append_run (fun e : Entry Column => BitYFlag.entry (code e.1) e.2) a b ρ
  have shape (es : List (Entry Column)) : BitYFlag.pack code es =
      listTree (fun e : Entry Column => BitYFlag.entry (code e.1) e.2) es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      change T.pair _ (BitYFlag.pack code es) = T.pair _ (listTree _ es)
      rw [ih]
  simpa only [vec_eq, ←shape, TreeIO.frame, BitYSparseCode.push, Nat.mul_comm] using run

private theorem loop_call {c : Resident} {as : List SignedAtom} {flags : List (Entry Column)} {fee : ℕ}
    (trace : Trace c as flags fee) :
    Within loop (frame loop (listTree signedAtomTree as) c.tree) (BitYFlag.pack code flags) fee := by
  induction trace with
  | done => exact (Within.arg.no Within.literal).mono (by decide)
  | @step a one as rest used trace ih =>
    let ρ := frame loop (listTree signedAtomTree (a::as)) c.tree
    have x : Within .arg ρ (listTree signedAtomTree (a::as)) 2 := .arg
    have cfg : Within .outer ρ c.tree 3 := .outer
    have count := one.count.run cfg.right x.left.left.left
    have book := cfg.left
    rw [one.book] at book
    have actual := (MainExpandedAtomParityCm.counted one.input).run Within.literal
      (x.left.mk (book.mk count))
    have tail := Within.app Within.self x.right ih
    have append := append_flags (MainExpandedAtomParityCm.flags one.input) rest ρ
    exact (x.yes (Within.app Within.lam (actual.left.right.mk tail) append)).mono (by omega)

@[expose] def terms (es : List (Entry Column)) : List (Entry ℕ) := es.map fun e => (code e.1,e.2)

theorem terms_positive (e : Entry ℕ) {es : List (Entry Column)} (mem : e ∈ terms es) : 0 < e.1 := by
  obtain ⟨prev, _, rfl⟩ := List.mem_map.mp mem
  exact Wave3GCRTParityLabels.code_positive prev.1

@[expose] def input (c : Resident) (r : Row StampedAtom) (original : T) (retained : Bool) : T :=
  .pair c.tree (.pair (.pair (.bit retained) original) (ExpandedSignedSplitCm.output r))

private def body : T :=
  let info := T.arg.snd.fst
  let split := T.arg.snd.snd
  let flags := T.app ((T.literal loop).mk T.arg.fst) split.snd.snd
  (info.mk (split.mk flags)).mk (.literal (.bit true))

def program : T := .pair body .nil

theorem counted (c : Resident) (r : Row StampedAtom) (original : T) (retained : Bool)
    {es : List (Entry Column)} {work : ℕ} (trace : Trace c (ExpandedSignedSplitCm.atomPart r.entries) es work) :
    Call program (input c r original retained)
      (.pair (ExpandedSignedParityCm.frameInput r original retained (terms es)) (.bit true)) (work+30) := by
  apply Call.body
  let ρ := frame body (input c r original retained) .nil
  have x : Within .arg ρ (input c r original retained) 2 := .arg
  have actual := Within.app (Within.literal.mk x.left) x.right.right.right.right (loop_call trace)
  have packed : BitYFlag.pack code es = BitYFlag.pack id (terms es) := by
    simp [BitYFlag.pack, terms, Function.comp_def]
  rw [packed] at actual
  exact ((x.right.left.mk (x.right.right.mk actual)).mk Within.literal).mono (by omega)

def block := TreeIO.body program

theorem run (c : Resident) (r : Row StampedAtom) (original : T) (retained : Bool)
    {es : List (Entry Column)} {work : ℕ} (trace : Trace c (ExpandedSignedSplitCm.atomPart r.entries) es work) :
    block.Exec (state (input c r original retained) true)
      (state (ExpandedSignedParityCm.frameInput r original retained (terms es)) true)
      (TreeIO.bill program (input c r original retained)
        (ExpandedSignedParityCm.frameInput r original retained (terms es)) true (work+30)) :=
  TreeIO.one (counted c r original retained trace)

end MainExpandedFlagsCm

#print axioms MainExpandedFlagsCm.run
