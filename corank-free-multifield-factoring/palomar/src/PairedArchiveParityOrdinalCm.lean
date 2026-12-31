/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedBandOrdinalCm
public import ReversePublicFrontierTreeCm
public import MainExpandedAtomParityCm
public import ExpandedSignedSplitCm

public section

/-! Store corrected public frames directly as the chronological list tree
on tape (`indexBlock` is a 1-tick no-op) and provide linear ordinal lookup
for reference specifications. -/
noncomputable section
namespace PairedArchiveParityOrdinalCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (state)
open CorrectedPrivateSurveyCm (Public)
open CorrectedPublicLowerDemandCm (frame)
open ReversePublicFrontierTreeCm (rows)
open Wave3GCRTParityLabels (Column code)
open ExpandedSignedSplitCm (SignedAtom signedAtomTree)
open BitYReconstruct (absInt abs_int)

set_option warningAsError true
set_option maxRecDepth 26000
set_option maxHeartbeats 2300000

@[expose] def table (_ : ℕ) (rs : List Public) : T := rows rs

@[expose] def listRead : T → ℕ → T
  | .nil, _ => .nil
  | .pair x _, 0 => .pair x .nil
  | .pair _ xs, j + 1 => listRead xs j

theorem at_ordinal (rs : List Public) (i j : ℕ) (r : Public) (hit : rs[j]? = some r) :
    listRead (table i rs) j = .pair (frame r) .nil := by
  unfold table
  induction rs generalizing j with
  | nil => simp at hit
  | cons p ps ih =>
    cases j with
    | zero =>
      have eq : p = r := Option.some.inj hit
      simp [rows, listRead, eq]
    | succ j =>
      simpa [rows, listRead] using ih j (by simpa using hit)

@[expose] def indexBlock : Block Pair.Port := Order.Control.one (fun _ _ => .stay)

theorem indexed (rs : List Public) :
    indexBlock.Exec (state (rows rs) true) (state (table 0 rs) true) 1 := by
  apply Order.Control.exec
  intro _
  rfl

@[expose] def Input (a : SignedAtom) (dict : T) := T.pair (signedAtomTree a) dict

@[expose] def flags (a : SignedAtom) (r : Wave3GCRTParityRow.Request) :=
  if a.2.natAbs % 2 = 0 then [] else r.other

@[expose] def output (a : SignedAtom) (r : Wave3GCRTParityRow.Request) : T :=
  .pair (T.pair (signedAtomTree a) r.archive.tree) (BitYFlag.pack code (flags a r))

private def nthBody : T :=
  .branch T.arg.fst (.literal .nil)
    (.branch T.arg.snd (T.arg.fst.fst.mk (.literal .nil))
      (.app .self (T.arg.fst.snd.mk (.app predCode T.arg.snd))))

private theorem pred_within {P ρ : T} {n c : ℕ} (h : Within P ρ (num n) c) :
    Within (.app predCode P) ρ (num (n - 1)) (c + 15 * n.size + 6) := by
  obtain ⟨r, _, e⟩ := h
  exact Within.mono (BitYArithmetic.pred_counted e) (by omega)

private theorem nth_counted (dict : T) (j B : ℕ) (small : j.size ≤ B) (ctx : T) :
    Within nthBody (TreeIO.frame nthBody (.pair dict (num j)) ctx) (listRead dict j)
      (j * (15 * B + 30) + 16) := by
  induction j generalizing dict with
  | zero =>
    cases dict with
    | nil =>
      exact (Within.arg.left.no Within.literal).mono (by simp)
    | pair x xs =>
      let ρ := TreeIO.frame nthBody (.pair (.pair x xs) (num 0)) ctx
      have a : Within .arg ρ (.pair (.pair x xs) (num 0)) 2 := .arg
      have idx : Within T.arg.snd ρ .nil 3 := by simpa only [num_zero] using a.right
      have head := a.left.left.mk (Within.literal (y := T.nil))
      exact (a.left.yes (idx.no head)).mono (by simp)
  | succ k ih =>
    cases dict with
    | nil =>
      exact (Within.arg.left.no Within.literal).mono (by simp)
    | pair x xs =>
      let ρ := TreeIO.frame nthBody (.pair (.pair x xs) (num (k + 1))) ctx
      have a : Within .arg ρ (.pair (.pair x xs) (num (k + 1))) 2 := .arg
      have dec : Within (.app predCode T.arg.snd) ρ (num k) (3 + 15 * (k + 1).size + 6) := by
        simpa only [Nat.add_sub_cancel] using pred_within a.right
      have kSmall : k.size ≤ B := (Nat.size_le_size (Nat.le_succ k)).trans small
      have step := Within.app Within.self (a.left.right.mk dec) (ih xs kSmall)
      have inner := a.right.positive (a := T.arg.fst.fst.mk (.literal .nil)) (Nat.succ_pos k) step
      refine (a.left.yes (a := .literal .nil) inner).mono ?_
      simp only [Nat.add_mul, one_mul]
      omega

private def stored : T := .app (.lam nthBody) (T.arg.snd.mk T.arg.fst.fst.snd.fst)

private def refuse : T := (T.outer.fst.fst.mk (.literal .nil)).mk (.literal (.bit false))

private def found : T :=
  let corrected := T.arg.fst.snd.snd
  let signed := T.outer.fst.fst
  let status := T.app (T.app modCode (absInt signed.snd)) (.literal (num 2))
  let terms := T.branch status (.literal .nil) corrected.snd
  .branch .arg refuse (.branch T.arg.fst.snd.fst
    ((signed.mk corrected.fst).mk terms |>.mk (.literal (.bit true))) refuse)

def program : T := .pair (.app (.lam found) stored) .nil

@[expose] def fee (a : SignedAtom) :=
  a.1.ordinal * (15 * a.1.ordinal.size + 30) + 15 * a.2.natAbs.size +
    BitYArithmetic.divCost a.2.natAbs 2 + 160

theorem counted (a : SignedAtom) (dict : T) (r : Wave3GCRTParityRow.Request) (limit : ℕ)
    (fit : ∀ e ∈ Wave3GCRTParityRow.entries r, (code e.1).size ≤ limit)
    (read : listRead dict a.1.ordinal = .pair (frame (.archive r limit fit)) .nil) :
    Call program (Input a dict) (.pair (output a r) (.bit true)) (fee a) := by
  apply Call.body
  let ρ := TreeIO.frame (.app (.lam found) stored) (Input a dict) .nil
  have args : Within .arg ρ (Input a dict) 2 := .arg
  have selected : Within stored ρ (.pair (frame (.archive r limit fit)) .nil)
      (a.1.ordinal * (15 * a.1.ordinal.size + 30) + 36) := by
    rw [← read]
    exact (Within.app Within.lam (args.right.mk args.left.left.right.left)
      (nth_counted dict a.1.ordinal a.1.ordinal.size le_rfl ρ)).mono (by omega)
  let env := TreeIO.frame found (.pair (frame (.archive r limit fit)) .nil) ρ
  have raw : Within .arg env (.pair (frame (.archive r limit fit)) .nil) 2 := .arg
  have context : Within T.outer.fst env (Input a dict) 4 := Within.outer.left
  have mod := BitYPre.mod_apply (abs_int context.left.right) (Within.literal (y := num 2))
  have vals : Within T.arg.fst.snd.snd.snd env (BitYFlag.pack code r.other) 6 := raw.left.right.right.right
  have archive : Within T.arg.fst.snd.snd.fst env r.archive.tree 6 := raw.left.right.right.left
  have branch : Within (T.branch (T.app (T.app modCode (absInt T.outer.fst.fst.snd)) (.literal (num 2)))
      (.literal .nil) T.arg.fst.snd.snd.snd) env (BitYFlag.pack code (flags a r))
      (15 * a.2.natAbs.size + BitYArithmetic.divCost a.2.natAbs 2 + 80) := by
    by_cases h : a.2.natAbs % 2 = 0
    · rw [h, num_zero] at mod
      simp only [flags, h, ite_true]
      exact (mod.no Within.literal).mono (by omega)
    · simp only [flags, ite_eq_right h]
      exact (mod.positive (Nat.pos_of_ne_zero h) vals).mono (by omega)
  have hit := raw.yes (a := refuse) (raw.left.right.left.no (b := refuse)
    (((context.left.mk archive).mk branch).mk (Within.literal (y := .bit true))))
  have step := Within.app Within.lam selected hit
  exact step.mono (by unfold fee; omega)

def block := TreeIO.body program

theorem reached (a : SignedAtom) (rs : List Public) (r : Wave3GCRTParityRow.Request) (limit : ℕ)
    (fit : ∀ e ∈ Wave3GCRTParityRow.entries r, (code e.1).size ≤ limit)
    (hit : rs[a.1.ordinal]? = some (.archive r limit fit))
    (field : a.1.field = r.archive.field)
    (atom : a.1.atom = Wave3GCRTArchiveCorrection.atom r.archive) :
    block.Exec (state (Input a (table 0 rs)) true) (state (output a r) true)
      (TreeIO.bill program (Input a (table 0 rs)) (output a r) true (fee a)) ∧
      a.1.field = r.archive.field ∧ a.1.atom = Wave3GCRTArchiveCorrection.atom r.archive := by
  have read := at_ordinal rs 0 a.1.ordinal (.archive r limit fit) hit
  exact ⟨TreeIO.one (counted a (table 0 rs) r limit fit read), field, atom⟩

end PairedArchiveParityOrdinalCm

#print axioms PairedArchiveParityOrdinalCm.indexed
#print axioms PairedArchiveParityOrdinalCm.reached
