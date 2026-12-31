module

public import SignedArchiveCorrectionCm
public import SelectedRationalRootsCm
public import BitYReconstructRational
public import BitYReconstructEncounterAtom
public import BitTapePackWire
import all BitYReconstructRational
import all BitYReconstructEncounterAtom
import all BitTapePackWire

public section

/-! Select the actual archive and terminal trees with the validated
reply. The signed correction is evaluated after selection on those trees,
including each terminal atom and its field occurrence. -/
noncomputable section
namespace ReachedSignedEvaluatorCm

open BitTape BitXCode BitYCost BitYReconstruct
open BitYReconstructEncounter (gather gather_run blockPrice atomBody atomPrice atom_run)
open MainInternalRequestLoop (Word)
open LiteralPublicRational (Entry)
open FifthSignedSourceWord (correction)
open BandArchiveRationalParityCm (Archive)
open BitTape.Packing
open NativeMixedLedger (Family)
open BitPublicBackendClock (keyWidths rationalRun)
open BitPublicRationalReserve (exponentMass)

set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

inductive Source where
  | archive (a : Archive)
  | terminal (field : ℕ) (word : Word)
  | signed (entries : List Entry)

@[expose] def entries : Source → List Entry
  | .archive a => SignedArchiveCorrectionCm.entries a
  | .terminal field word => word.flatMap (correction field)
  | .signed es => es

@[expose] def tree : Source → T
  | .archive a => .pair (.bit true) a.tree
  | .terminal field word => .pair (.bit false) (.pair (.bit true)
    (.pair (num field) (BitTape.Private.Log.wordTree word)))
  | .signed es => .pair (.bit false) (.pair (.bit false) (listTree entryTree es))

@[expose] def shape (W : ℕ) : Source → Prop
  | .terminal field word => field.size ≤ W ∧ ∀ a ∈ word, BitFlagRowData.Atoms a W W
  | _ => True

@[expose] def rowCost (W : ℕ) : Source → ℕ
  | .archive a => SignedArchiveCorrectionCm.visits a + 20
  | .terminal _ ws => blockPrice (atomPrice W) (W+2) ws.length + 40
  | .signed _ => 20

private def atomGather : T :=
  gather (.mk (.literal atomBody) (.mk T.arg.snd.snd.fst (.literal (num 1)))) T.arg.snd.snd.snd

private def rowBody : T :=
  .branch T.arg.fst (.branch T.arg.snd.fst T.arg.snd.snd atomGather)
    (.fst (.app (.literal SignedArchiveCorrectionCm.program) T.arg.snd))

def rowProgram := T.pair rowBody .nil

theorem row_call (W : ℕ) (Wpos : 1 ≤ W) (s : Source) (fits : shape W s) :
    Call rowProgram (tree s) (listTree entryTree (entries s)) (rowCost W s) := by
  apply Call.body
  cases s with
  | archive a =>
    let env := TreeIO.frame rowBody (tree (.archive a)) .nil
    have corrected : Call SignedArchiveCorrectionCm.program a.tree
        (.pair (listTree entryTree (entries (.archive a))) (.bit true))
        (SignedArchiveCorrectionCm.visits a) := by
      apply Call.body
      exact ((BitYSeed.priced SignedArchiveCorrectionCm.fast a _).mk Within.literal)
    have read := corrected.run (ρ := env) (Within.literal (y := SignedArchiveCorrectionCm.program))
      (Within.arg (x := tree (.archive a)) (f := rowProgram)).right
    exact (Within.yes (Within.arg (x := tree (.archive a)) (f := rowProgram)).left read.left).mono
      (by simp [rowCost]; omega)
  | signed es =>
    have h := Within.arg (x := tree (.signed es)) (f := rowProgram)
    exact (Within.no h.left (Within.no h.right.left h.right.right)).mono (by simp [rowCost])
  | terminal field word =>
    obtain ⟨fieldFit, atomFit⟩ := fits
    let env := TreeIO.frame rowBody (tree (.terminal field word)) .nil
    have h := Within.arg (x := tree (.terminal field word)) (f := rowProgram)
    have callback : Within (.mk (.literal atomBody) (.mk T.arg.snd.snd.fst (.literal (num 1)))) env
        (.pair atomBody (.pair (num field) (num 1))) 9 :=
      Within.mk Within.literal (Within.mk h.right.right.left Within.literal)
    have atomBounds : ∀ a ∈ word, (correction field a).length ≤ W+2 := by
      intro a mem
      have size := (atomFit a mem).2.1
      simp [correction]
      omega
    have produce (a) (mem : a ∈ word) (t : T) (represented : BitYPublic.RAtom a t) :
        Call (.pair atomBody (.pair (num field) (num 1))) t
          (listTree entryTree (correction field a)) (atomPrice W) := by
      have one : (1 : ℕ).size ≤ W := Wpos
      simpa [BitYReconstructEncounter.block] using atom_run fieldFit one (atomFit a mem) represented
    have value := gather_run (BitTape.Private.Log.word_repr word) atomBounds produce callback h.right.right.right
    exact (Within.no h.left (Within.yes h.right.left value)).mono (by simp [rowCost]; omega)

@[expose] def metadata (budget N k : ℕ) (family : T) :=
  T.pair (num budget) (.pair (num N) (.pair (num k) family))

private def afterRows : T :=
  let m := T.outer.fst.fst
  .mk (rationalCode m.fst m.snd.fst m.snd.snd.fst m.snd.snd.snd .arg) (.literal (.bit true))

private def evaluateBody : T :=
  .app (.lam afterRows) (gather (.literal rowProgram) T.arg.snd)

def program := T.pair evaluateBody .nil

@[expose] def signed (rs : List Source) := rs.flatMap entries

@[expose] def outcome {N k : ℕ} (budget : ℕ) (F : Family N k) (rs : List Source) :=
  rationalRun budget F.keyResidue (signed rs)

@[expose] def work {N k : ℕ} (budget W K L B C : ℕ) (F : Family N k) (rs : List Source) :=
  blockPrice K L rs.length +
    rationalWork (budget.size+N.size+k.size+B+C+W+1)*((outcome budget F rs).2+1)+80

theorem counted {N k C : ℕ} (budget W M K L B : ℕ) (F : Family N k) (f : T)
    (big : 1 < N) (ready : BitYFlag.Ready F f C) (rs : List Source) (positive : 1 ≤ M)
    (fits : ∀ r ∈ rs, shape M r ∧ (entries r).length ≤ L ∧ rowCost M r ≤ K)
    (keys : keyWidths (signed rs) ≤ W) (mass : (exponentMass (signed rs)).size ≤ W)
    (debit : (outcome budget F rs).2.size ≤ B) :
    Call program (.pair (metadata budget N k f) (listTree tree rs))
      (.pair (runTree (outcomeTree (residue N)) (outcome budget F rs)) (.bit true))
      (work budget W K L B C F rs) := by
  apply Call.body
  let input := T.pair (metadata budget N k f) (listTree tree rs)
  let env := TreeIO.frame evaluateBody input .nil
  have h : Within .arg env input 2 := Within.arg
  have readRows := gather_run (R := fun s t => t = tree s) (list_repr (R := fun s t => t = tree s) (enc := tree) (fun _ => rfl) rs)
    (fun r present => (fits r present).2.1)
    (fun r present t same => by rw [same]; exact (row_call M positive r (fits r present).1).mono (fits r present).2.2)
    (Within.literal (ρ := env) (y := rowProgram)) h.right
  let ctx := T.pair (listTree entryTree (signed rs)) (.pair afterRows env)
  have p : Within .arg ctx (listTree entryTree (signed rs)) 2 := Within.arg
  have old : Within T.outer.fst.fst ctx (metadata budget N k f) 5 := Within.outer.left.left
  have rational := rational_counted big ready keys mass debit old.left old.right.left old.right.right.left
    old.right.right.right p
  exact (Within.app Within.lam readRows (rational.mk Within.literal)).mono (by unfold work outcome; omega)

/-- Each retained row contributes one cons cell. The nil terminator is
added once after the physical binary reply selects its actual row trees. -/
@[expose] def fragment (r : Source) := Cell.bit false :: TreeIO.tape (tree r)
@[expose] def view (rs : List Source) := rs.map fragment

@[expose] def picked (rs : List Source) (reply : Pick.Answer) := SelectedRationalRootsCm.chosen rs reply

private theorem listTape (rs : List Source) :
    (rs.map fragment).flatten ++ [.bit true] = TreeIO.tape (listTree tree rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, ih, listTree_cons]
    simp [fragment, TreeIO.tape, TreeIO.word, bits]

theorem view_exact (rs : List Source) (reply : Pick.Answer) :
    (LedgerSelectedRowsCm.chosen (view rs) reply).flatten ++ [.bit true] =
      TreeIO.tape (listTree tree (picked rs reply)) := by
  rw [view, SelectedRationalRootsCm.chosen_map]
  exact listTape _


abbrev Arithmetic := Pair.Port ⊕ Bool

@[expose] def arithmeticBank (p : Store Pair.Port Cell) (fragments header : List Cell) : Store Arithmetic Cell
  | .inl i => p i
  | .inr false => fragments
  | .inr true => header

private def catLink (head : Bool) : Link Once.Port Arithmetic where
  toSlot | .x => some (.inr head) | .out => some (.inl .x)
  fromSlot | .inl .x => some .out | .inr b => if b = head then some .x else none | _ => none
  forward := by intro i j h; cases i <;> cases h <;> simp
  backward := by
    rintro (t|b) i h
    · cases t <;> cases h; rfl
    · change (if b = head then some Once.Port.x else none) = some i at h
      by_cases same : b = head
      · subst b
        simp at h
        subst i
        rfl
      · simp [same] at h

private def evaluateLink : Link Pair.Port Arithmetic where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

private def assemble (head : Bool) := (catLink head).subcall Wire.Cat.block
private def arithmetic := ((assemble false).seq (assemble true)).seq (evaluateLink.subcall (TreeIO.body program))

def block := SelectedRationalRootsCm.block (Sum.inr false) arithmetic

@[expose] def header (budget N k : ℕ) (f : T) : List Cell := .bit false :: TreeIO.tape (metadata budget N k f)

def price {N k : ℕ} (budget W K L B C : ℕ) (F : Family N k) (f : T) (rs : List Source) :=
  let input := T.pair (metadata budget N k f) (listTree tree rs)
  let output := runTree (outcomeTree (residue N)) (outcome budget F rs)
  2*(rs.map fragment).flatten.length+2+1+(2*(header budget N k f).length+2)+1+
    TreeIO.bill program input output true (work budget W K L B C F rs)

/-- Run the checked signed evaluator on the exact validated selection.
The physical output contains the rational accumulator or early outcome
from those actual corrected row entries. -/
theorem exec {N k C : ℕ} (width budget W M K L B : ℕ) (F : Family N k) (f : T)
    (big : 1 < N) (ready : BitYFlag.Ready F f C) (rs : List Source) (reply : Pick.Answer)
    (positive : 1 ≤ M) (fits : ∀ r ∈ picked rs reply, shape M r ∧ (entries r).length ≤ L ∧ rowCost M r ≤ K)
    (keys : keyWidths (signed (picked rs reply)) ≤ W) (mass : (exponentMass (signed (picked rs reply))).size ≤ W)
    (debit : (outcome budget F (picked rs reply)).2.size ≤ B) :
    let rows := picked rs reply
    let target := runTree (outcomeTree (residue N)) (outcome budget F rows)
    block.Exec
      (SelectedRationalRootsCm.bank (LedgerSelectedRowsCm.input width (view rs) reply)
        (arithmeticBank (TreeIO.state .nil true) [] (header budget N k f)))
      (SelectedRationalRootsCm.bank (SelectedRationalRootsCm.drained (LedgerSelectedRowsCm.output (view rs) reply))
        (arithmeticBank (TreeIO.state target true) [] []))
      (SelectedRationalRootsCm.fee width (view rs) reply (price budget W K L B C F f rows)) := by
  intro rows target
  let fragments := (rows.map fragment).flatten
  let head := header budget N k f
  let chosenTree := listTree tree rows
  let input := T.pair (metadata budget N k f) chosenTree
  have complete : fragments ++ TreeIO.tape .nil = TreeIO.tape chosenTree := listTape rows
  have layout : head ++ TreeIO.tape chosenTree = TreeIO.tape input := by
    simp [head, header, input, TreeIO.tape, TreeIO.word, bits]
  have cat := Wire.Cat.exec fragments (TreeIO.tape .nil)
  rw [complete] at cat
  have attach := (catLink false).subrun cat
    (m := arithmeticBank (TreeIO.state .nil true) fragments head)
    (s := arithmeticBank (TreeIO.state chosenTree true) [] head)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (i|(_|_)) h
      · cases i <;> first | rfl | cases h
      · cases h
      · rfl)
  have catHead := Wire.Cat.exec head (TreeIO.tape chosenTree)
  rw [layout] at catHead
  have setup := (catLink true).subrun catHead
    (m := arithmeticBank (TreeIO.state chosenTree true) [] head)
    (s := arithmeticBank (TreeIO.state input true) [] [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (i|(_|_)) h
      · cases i <;> first | rfl | cases h
      · rfl
      · cases h)
  have run := evaluateLink.subrun (TreeIO.one (counted budget W M K L B F f big ready rows positive fits keys mass debit))
    (m := arithmeticBank (TreeIO.state input true) [] []) (s := arithmeticBank (TreeIO.state target true) [] [])
    (by intro i; rfl) (by intro i; rfl) (by rintro (i|(_|_)) h <;> first | rfl | cases h)
  apply SelectedRationalRootsCm.selected_exec (.inr false) arithmetic width (view rs) reply
    (ready := arithmeticBank (TreeIO.state .nil true) fragments head)
  · rfl
  · change fragments = _
    rw [view, SelectedRationalRootsCm.chosen_map]
    rfl
  · rintro (i|(_|_)) h <;> first | rfl | exact (h rfl).elim
  · exact (attach.seq setup).seq run

end ReachedSignedEvaluatorCm

#print axioms ReachedSignedEvaluatorCm.row_call
#print axioms ReachedSignedEvaluatorCm.counted
#print axioms ReachedSignedEvaluatorCm.view_exact

#print axioms ReachedSignedEvaluatorCm.exec
