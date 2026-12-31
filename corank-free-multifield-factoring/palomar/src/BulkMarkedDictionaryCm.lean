/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkReportCutoffCm
public import BitYReconstructEncounterNumbers
public import BitYTrie
import all BitYReconstructEncounterNumbers
import all BitYTrie

public section

/-! Store a validated bulk report at its field, prime and slope key.
The trie can keep any valid witness when the same key occurs again. -/
noncomputable section
namespace BulkMarkedDictionaryCm

open BitTape BitXCode BitYCost
open BandShellRequestsCm (Label)
open BandArchiveRationalParityCm (Archive)
open BitYReconstructEncounter (pairCode pair_run arith)

set_option maxRecDepth 30500
set_option maxHeartbeats 4800000

@[expose] def key (l : Label) := Nat.pair l.field (Nat.pair l.prime l.slope)

theorem key_injective : Function.Injective key := by
  intro l r same
  have outer := Nat.pair_eq_pair.mp same
  have inner := Nat.pair_eq_pair.mp outer.2
  cases l
  cases r
  cases outer.1
  cases inner.1
  cases inner.2
  rfl

private def encode (x : T) := pairCode x.fst (pairCode x.snd.fst x.snd.snd)

@[expose] def room (l : Label) := l.field.size+l.prime.size+l.slope.size+(Nat.pair l.prime l.slope).size

@[expose] def encodeFee (l : Label) (visits : ℕ) := 36*visits+90+5*arith (room l)

private theorem encoded {x ρ : T} {visits : ℕ} {l : Label}
    (a : Within x ρ l.tree visits) :
    Within (encode x) ρ (num (key l)) (encodeFee l visits) := by
  have p := pair_run a.right.left a.right.right (W:=room l) (by unfold room; omega) (by unfold room; omega)
  have whole := pair_run a.left p (W:=room l) (by unfold room; omega) (by unfold room; omega)
  exact whole.mono (by unfold encodeFee; omega)

@[expose] def store (dict : T) (lo : ℕ) (tag : Label) (r : Archive) :=
  if BulkReportCutoffCm.bounded lo r.algebraic.factors
  then BitYTrie.write dict (key tag) (.pair r.tree .nil)
  else dict

theorem updated {dict : T} {lo : ℕ} {tag : Label} {r : Archive}
    (pass : BulkReportCutoffCm.bounded lo r.algebraic.factors = true) :
    BitYTrie.read (store dict lo tag r) (key tag) = .pair r.tree .nil := by
  simp [store, pass]

theorem preserves {dict : T} {lo : ℕ} {tag other : Label} {r : Archive} (different : tag ≠ other) :
    BitYTrie.read (store dict lo tag r) (key other) = BitYTrie.read dict (key other) := by
  have neq : key other ≠ key tag := fun h => different (key_injective h.symm)
  unfold store
  split <;> simp [BitYTrie.read_write, neq]

private def putBody : T :=
  let row := T.arg.fst
  let label := T.arg.snd.fst
  let lo := T.arg.snd.snd.fst
  let dict := T.arg.snd.snd.snd
  let test := T.app (.literal BulkReportCutoffCm.program) (row.snd.snd.mk lo)
  let value := row.mk (.literal .nil)
  let add := T.app (.lam BitYTrie.writeBody) (dict.mk ((encode label).mk value))
  (T.branch test dict add).mk (.literal (.bit true))

def put : T := .pair putBody .nil
def putBlock := TreeIO.body put

@[expose] def putInput (dict : T) (lo : ℕ) (tag : Label) (r : Archive) : T :=
  .pair r.tree (.pair tag.tree (.pair (num lo) dict))

@[expose] def putFee (lo : ℕ) (tag : Label) (r : Archive) :=
  BulkReportCutoffCm.fee lo r.algebraic.factors+encodeFee tag 4+50*(key tag).size+110

theorem put_counted (dict : T) (lo : ℕ) (tag : Label) (r : Archive) :
    Call put (putInput dict lo tag r) (.pair (store dict lo tag r) (.bit true))
      (putFee lo tag r) := by
  apply Call.body
  let ρ := TreeIO.frame putBody (putInput dict lo tag r) .nil
  change Within putBody ρ _ _
  have x : Within .arg ρ (putInput dict lo tag r) 2 := Within.arg
  have cutoff := (BulkReportCutoffCm.counted lo r.algebraic.factors).run
    (Within.literal (y:=BulkReportCutoffCm.program)) (x.left.right.right.mk x.right.right.left)
  have keyRun := encoded x.right.left
  have payload := x.left.mk (Within.literal (y:=T.nil))
  obtain ⟨steps, span, writeArg⟩ := x.right.right.right.mk (keyRun.mk payload)
  simp only [Nat.reduceAdd] at span
  have putRun := BitYTrie.write_app writeArg
  cases h : BulkReportCutoffCm.bounded lo r.algebraic.factors <;> rw [h] at cutoff
  · simpa only [store,h,Bool.false_eq_true,ite_false,putBody] using
      (cutoff.no x.right.right.right |>.mk (Within.literal (y:=T.bit true))).mono (j:=putFee lo tag r)
        (by unfold putFee; omega)
  · simpa only [store,h,ite_true,putBody] using
      (cutoff.yes ⟨_, Nat.le_refl _, putRun⟩ |>.mk (Within.literal (y:=T.bit true))).mono (j:=putFee lo tag r)
        (by unfold putFee; omega)

theorem inserted (dict : T) (lo : ℕ) (tag : Label) (r : Archive) :
    putBlock.Exec (TreeIO.state (putInput dict lo tag r) true)
      (TreeIO.state (store dict lo tag r) true)
      (TreeIO.bill put (putInput dict lo tag r) (store dict lo tag r) true (putFee lo tag r)) :=
  TreeIO.one (put_counted dict lo tag r)

private def getBody : T :=
  let lookup := T.app (.lam BitYTrie.readBody) (T.arg.fst.mk (encode T.arg.snd))
  lookup.mk (.literal (.bit true))

def get : T := .pair getBody .nil
def getBlock := TreeIO.body get
@[expose] def getFee (l : Label) := encodeFee l 3+30*(key l).size+55

theorem get_counted (dict : T) (tag : Label) :
    Call get (.pair dict tag.tree) (.pair (BitYTrie.read dict (key tag)) (.bit true)) (getFee tag) := by
  apply Call.body
  let ρ := TreeIO.frame getBody (.pair dict tag.tree) .nil
  have x : Within .arg ρ (.pair dict tag.tree) 2 := Within.arg
  obtain ⟨steps, span, readArg⟩ := x.left.mk (encoded x.right)
  simp only [Nat.reduceAdd] at span
  have hit := BitYTrie.read_app readArg
  exact (Within.mk ⟨_, Nat.le_refl _, hit⟩ Within.literal).mono (by unfold getFee; omega)

theorem looked (dict : T) (tag : Label) :
    getBlock.Exec (TreeIO.state (.pair dict tag.tree) true)
      (TreeIO.state (BitYTrie.read dict (key tag)) true)
      (TreeIO.bill get (.pair dict tag.tree) (BitYTrie.read dict (key tag)) true (getFee tag)) :=
  TreeIO.one (get_counted dict tag)

end BulkMarkedDictionaryCm

#print axioms BulkMarkedDictionaryCm.inserted
#print axioms BulkMarkedDictionaryCm.looked
