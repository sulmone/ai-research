/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedArchiveParityOrdinalCm

public section

/-! Read a band archive using its rebased atom ordinal. Retain the
original stamp and return false for a stamp below the band base. -/
noncomputable section
namespace PairedBandParityBaseCm

open BitTape BitXCode BitYCost
open TreeIO (state)
open ExpandedSignedSplitCm (SignedAtom signedAtomTree)
open PairedArchiveParityOrdinalCm (table)
open Wave3GCRTParityLabels (code)

set_option warningAsError true
set_option maxRecDepth 26000
set_option maxHeartbeats 2100000

@[expose] def localAtom (base : ℕ) (a : SignedAtom) : SignedAtom :=
  (⟨a.1.field, a.1.ordinal-base, a.1.atom⟩, a.2)

@[expose] def input (base : ℕ) (a : SignedAtom) (dict : T) :=
  T.pair (num base) (.pair (signedAtomTree a) dict)

private def moveBase : T :=
  let signed := T.arg.snd.fst
  let stamp := signed.fst
  let ordinal := T.app (T.app subCode stamp.snd.fst) T.arg.fst
  let moved := (stamp.fst.mk (ordinal.mk stamp.snd.snd)).mk signed.snd
  .app (.literal PairedArchiveParityOrdinalCm.program) (T.mk moved T.arg.snd.snd)

private def reattach : T :=
  let old := T.outer.fst.snd.fst
  let got := T.arg.fst
  ((old.mk got.fst.snd).mk got.snd).mk T.arg.snd

private def enough : T := T.app (T.app leCode T.arg.fst) T.arg.snd.fst.fst.snd.fst
private def refuse : T := (T.arg.snd.fst.mk (.literal .nil)).mk (.literal (.bit false))
private def body : T := .branch enough refuse (.app (.lam reattach) moveBase)

def program : T := .pair body .nil
def block := TreeIO.body program

@[expose] def fee (base : ℕ) (a : SignedAtom) :=
  PairedArchiveParityOrdinalCm.fee (localAtom base a) + 220*(base.size+a.1.ordinal.size+1)

@[expose] def output (base : ℕ) (a : SignedAtom) (r : Wave3GCRTParityRow.Request) : T :=
  .pair (.pair (signedAtomTree a) r.archive.tree)
    (BitYFlag.pack code (PairedArchiveParityOrdinalCm.flags (localAtom base a) r))

theorem counted (base j : ℕ) (a : SignedAtom) (rs : List CorrectedPrivateSurveyCm.Public)
    (r : Wave3GCRTParityRow.Request) (limit : ℕ)
    (fit : ∀ e ∈ Wave3GCRTParityRow.entries r, (code e.1).size ≤ limit)
    (ordinal : a.1.ordinal = base+j) (hit : rs[j]? = some (.archive r limit fit)) :
    Call program (input base a (table 0 rs)) (.pair (output base a r) (.bit true)) (fee base a) := by
  apply Call.body
  let data := input base a (table 0 rs)
  let ρ := TreeIO.frame body data .nil
  have x : Within .arg ρ data 2 := .arg
  have baseNum : Within T.arg.fst ρ (num base) 3 := x.left
  have stamp := x.right.left.left
  have number : Within T.arg.snd.fst.fst.snd.fst ρ (num a.1.ordinal) 7 := stamp.right.left
  have q := BitYPre.sub_apply number baseNum
  have moved : Within _ ρ (PairedArchiveParityOrdinalCm.Input (localAtom base a) (table 0 rs))
      (130*(base.size+a.1.ordinal.size+1)) :=
    (((stamp.left.mk (q.mk stamp.right.right)).mk x.right.left.right).mk x.right.right).mono (by omega)
  have selected : PairedArchiveParityOrdinalCm.listRead (table 0 rs) (localAtom base a).1.ordinal =
      .pair (CorrectedPublicLowerDemandCm.frame (.archive r limit fit)) .nil := by
    change PairedArchiveParityOrdinalCm.listRead (table 0 rs) (a.1.ordinal-base) = _
    rw [show a.1.ordinal-base = j by omega]
    exact PairedArchiveParityOrdinalCm.at_ordinal rs 0 j _ hit
  have lookup := (PairedArchiveParityOrdinalCm.counted (localAtom base a) (table 0 rs) r limit fit selected).run
    Within.literal moved
  let env := TreeIO.frame reattach (.pair (PairedArchiveParityOrdinalCm.output (localAtom base a) r) (.bit true)) ρ
  have given : Within .arg env (.pair (PairedArchiveParityOrdinalCm.output (localAtom base a) r) (.bit true)) 2 :=
    .arg
  have old : Within T.outer.fst.snd.fst env (signedAtomTree a) 6 := Within.outer.left.right.left
  have packed := ((old.mk given.left.left.right).mk given.left.right).mk given.right
  have located := Within.app Within.lam lookup packed
  have test := BitYPre.le_apply baseNum number
  have ordered : base ≤ a.1.ordinal := by omega
  rw [decide_eq_true ordered] at test
  exact (test.yes (a:=refuse) located).mono (by unfold fee; omega)

theorem read (base j : ℕ) (a : SignedAtom) (rs : List CorrectedPrivateSurveyCm.Public)
    (r : Wave3GCRTParityRow.Request) (limit : ℕ)
    (fit : ∀ e ∈ Wave3GCRTParityRow.entries r, (code e.1).size ≤ limit)
    (ordinal : a.1.ordinal = base+j) (hit : rs[j]? = some (.archive r limit fit)) :
    block.Exec (state (input base a (table 0 rs)) true) (state (output base a r) true)
      (TreeIO.bill program (input base a (table 0 rs)) (output base a r) true (fee base a)) :=
  TreeIO.one (counted base j a rs r limit fit ordinal hit)

theorem below (base : ℕ) (a : SignedAtom) (dict : T) (ordinary : a.1.ordinal < base) :
    Call program (input base a dict) (.pair (.pair (signedAtomTree a) .nil) (.bit false))
      (80*(base.size+a.1.ordinal.size+1)) := by
  apply Call.body
  let ρ := TreeIO.frame body (input base a dict) .nil
  have x : Within .arg ρ (input base a dict) 2 := .arg
  have compare := BitYPre.le_apply x.left x.right.left.left.right.left
  rw [decide_eq_false (not_le_of_gt ordinary)] at compare
  exact (compare.no (b:=.app (.lam reattach) moveBase)
    ((x.right.left.mk Within.literal).mk Within.literal)).mono (by omega)

private theorem exact_row (rs : List CorrectedPrivateSurveyCm.Public) (j : ℕ)
    (a : BandArchiveRationalParityCm.Archive)
    (h : (rs.map PairedBandOrdinalCm.archiveAt)[j]? = some (some a)) :
    ∃ (r : Wave3GCRTParityRow.Request) (limit : ℕ)
      (fit : ∀ e ∈ Wave3GCRTParityRow.entries r, (code e.1).size ≤ limit),
      rs[j]? = some (.archive r limit fit) ∧ r.archive = a := by
  rw [List.getElem?_map] at h
  cases indexed : rs[j]? with
  | none => simp [indexed] at h
  | some p =>
    cases p with
    | archive r limit fit =>
      have eq : r.archive = a := by simpa [indexed, PairedBandOrdinalCm.archiveAt] using h
      exact ⟨r, limit, fit, rfl, eq⟩
    | terminal r limit fit => simp [indexed, PairedBandOrdinalCm.archiveAt] at h

theorem pair_ordinals (base j : ℕ) (xs : List PairedBandSubstitutionCm.PairReceipt)
    (p : PairedBandSubstitutionCm.PairReceipt) (rows : List CorrectedPrivateSurveyCm.Public)
    (chronology : rows.map PairedBandOrdinalCm.archiveAt = PairedBandOrdinalCm.archives xs)
    (reached : xs[j]? = some p) :
    let locate (a : BandArchiveRationalParityCm.Archive) (physical : ℕ) :=
      ∃ (r : Wave3GCRTParityRow.Request) (limit : ℕ)
        (fit : ∀ e ∈ Wave3GCRTParityRow.entries r, (code e.1).size ≤ limit),
        rows[physical-base]? = some (.archive r limit fit) ∧ r.archive = a
    locate p.source (base+2*j) ∧ locate p.bulk (base+2*j+1) := by
  obtain ⟨src, bulk⟩ := PairedBandOrdinalCm.occurrence xs j p reached
  rw [← chronology] at src bulk
  refine ⟨?_, ?_⟩
  · simpa only [Nat.add_sub_cancel_left] using exact_row rows (2*j) p.source src
  · simp only []
    rw [show base+2*j+1-base = 2*j+1 by omega]
    exact exact_row rows (2*j+1) p.bulk bulk

end PairedBandParityBaseCm

#print axioms PairedBandParityBaseCm.read
#print axioms PairedBandParityBaseCm.below
#print axioms PairedBandParityBaseCm.pair_ordinals
