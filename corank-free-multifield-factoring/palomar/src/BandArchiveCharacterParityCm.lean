/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandArchiveIdealParityCm
public import Wave3GCompactProbeBook
public import BitYFlagPower
import all BitYFlagPower

public section

/-! Read the resident field's compact probe vector and evaluate every
actual Brown character at the archived point. Feed those field-tagged
bits to the existing rational/ideal parity writer. -/
noncomputable section
namespace BandArchiveCharacterParityCm

open BitTape BitXCode BitYCost
open BitYFeasible (Fast Num Small Index)
open BitYProbeCount (access rowIn tabulate)
open NativeMixedLedger (FieldSlot slotID)
open NativeInitializedField (Proposal)
open NativeProbeIdealField (count)
open BitTape.Probe.Cache (item vec read_bank read_vec)
open BandArchiveRationalParityCm (Archive)
open MultiFieldAlignmentCm (Column)
open SparseParityRuns (Entry)

set_option maxHeartbeats 2500000
set_option maxRecDepth 26000

structure Request where
  N : ℕ
  slots : ℕ
  degree : FieldSlot slots → ℕ
  fields : ∀ i, Proposal N (degree i)
  probes : LateUniformProbeFamily.Tuple fields
  archive : Archive
  field : FieldSlot slots
  sameField : archive.field = slotID field

@[expose] noncomputable def Request.count (r : Request) := NativeProbeIdealField.count (r.fields r.field)

@[expose] noncomputable def input (r : Request) : T :=
  .pair r.archive.tree
    (.pair (Wave3GCompactProbeBook.packed r.fields r.probes) (num r.count))

@[expose] noncomputable def prime (r : Request) (j : Fin r.count) : ℕ := (r.probes r.field j).val.p
@[expose] noncomputable def root (r : Request) (j : Fin r.count) : ZMod (prime r j) := (r.probes r.field j).val.r

@[expose] noncomputable def value (r : Request) (j : Fin r.count) : ZMod 2 :=
  if LiteralPublicFlags.probeBit ((r.archive.point.1 : ZMod (prime r j)) -
      (r.archive.point.2 : ZMod (prime r j)) * root r j) then 1 else 0

@[expose] noncomputable def characters (r : Request) : List (Entry Column) :=
  List.ofFn fun j => (.character r.archive.field j.val, value r j)

theorem field_tags (r : Request) : ∀ c ∈ characters r, ∃ j, c.1 = .character r.archive.field j := by
  intro c mem
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
  exact ⟨j.val, rfl⟩

theorem character_negative (r : Request) (j : Fin r.count)
    [Fact (prime r j).Prime] :
    value r j = 1 ↔
      quadraticChar (ZMod (prime r j)) ((r.archive.point.1 : ZMod (prime r j)) -
        (r.archive.point.2 : ZMod (prime r j)) * root r j) = -1 := by
  rw [← LiteralPublicFlags.probe_bit]
  unfold value
  split <;> simp_all

@[expose] noncomputable def room (r : Request) :=
  r.archive.field.size + r.archive.point.1.size + r.archive.point.2.size +
    r.slots + r.count + (List.ofFn fun j => (prime r j).size).sum + 1

/-- Slot-independent room for the post-selection parity evaluation (`Rate 0`, zero `r.slots`). -/
@[expose] noncomputable def selectedRoom (r : Request) : ℕ :=
  r.archive.field.size + r.archive.point.1.size + r.archive.point.2.size +
    r.count + (List.ofFn fun j => (prime r j).size).sum + 1

private theorem archiveFast : Fast input room (fun r => r.archive.tree) :=
  (Fast.input (e := input) (w := room)).left

private theorem fieldFast : Num input room (fun r => r.archive.field) :=
  ⟨Small.scale.mono (fun r => by unfold room; omega), archiveFast.left.left⟩

private theorem countSmall : Small room Request.count :=
  Small.scale.mono (fun r => by unfold room; omega)

private theorem countFast : Num input room Request.count :=
  Num.of_small countSmall ((Fast.input (e := input) (w := room)).right.right)

private theorem slotsSmall : Small room Request.slots :=
  Small.scale.mono (fun r => by unfold room; omega)

private theorem accessSmall {S : Type} {w f : S → ℕ} (h : Small w f) :
    Small w (fun s => access (f s)) :=
  h.mul (((Small.const 15).mul h.bits).add (.const 30))

private theorem slotFast : Fast input room (fun r => BitYFamily.slot r.field) := by
  have field := fieldFast
  apply (BitYProbeCount.chooseBit (field.eq_test (.const 0)) (.const .nil)
    ((field.sub (.const 1)).fast.pair (.const .nil))).output_eq
  intro r
  rw [r.sameField]
  cases h : r.field with
  | none => simp [slotID, BitYFamily.slot]
  | some i => simp [slotID, BitYFamily.slot]

private noncomputable def itemAt (r : Request) (j : Fin r.count) : T := item (r.probes r.field j)

private noncomputable def fieldVector (r : Request) : T := vec (itemAt r)

private theorem vectorFast : Fast input room fieldVector :=
  BitYProbeCount.request ((Fast.input (e := input) (w := room)).right.left) slotFast
    ((accessSmall slotsSmall).add (.const 15))
    (fun r => read_bank (fun i => vec (fun j => item (r.probes i j))) r.field)

noncomputable def selectedInput (r : Request) : T :=
  .pair r.archive.tree (.pair (fieldVector r) (num r.count))

theorem selectedFast : Fast input room selectedInput :=
  archiveFast.pair (vectorFast.pair countFast.fast)

/-! ### Explicit Linear-Access Field Vector Selection (`selectExplicit`) -/

private theorem pred_visit_local {A ρ : T} {a h : ℕ} (arg : Within A ρ (num a) h) :
    Within (.app predCode A) ρ (num (a - 1)) (h + 15 * a.size + 6) := by
  obtain ⟨i, le, ev⟩ := arg
  obtain ⟨c, hc, run⟩ := BitYArithmetic.pred_counted ev
  exact ⟨c, by omega, run⟩

private def slotExplicit : T :=
  let fld := T.arg.fst.fst.fst
  .branch fld (.literal .nil) (.mk (.app predCode fld) (.literal .nil))

private theorem slotExplicit_counted (r : Request) (environment : T) :
    Within slotExplicit (.pair (input r) environment) (BitYFamily.slot r.field)
      (15 * r.archive.field.size + 25) := by
  have hFld : Within T.arg.fst.fst.fst (.pair (input r) environment) (num r.archive.field) 5 :=
    Within.arg.left.left.left
  rw [r.sameField] at hFld ⊢
  cases h : r.field with
  | none =>
    rw [h] at hFld
    simp only [slotID, BitYFamily.slot] at hFld ⊢
    exact (hFld.no (Within.literal (y := .nil))).mono (by omega)
  | some j =>
    rw [h] at hFld
    simp only [slotID, BitYFamily.slot] at hFld ⊢
    have dec := pred_visit_local hFld
    rw [Nat.add_sub_cancel] at dec
    exact (Within.positive hFld (Nat.succ_pos j.val)
      (dec.mk (Within.literal (y := .nil)))).mono (by omega)

private def vectorExplicit : T :=
  .app T.arg.snd.fst slotExplicit

private theorem vectorExplicit_counted (r : Request) (environment : T) :
    Within vectorExplicit (.pair (input r) environment) (fieldVector r)
      (access r.slots + 15 * r.archive.field.size + 50) := by
  have hBook : Within T.arg.snd.fst (.pair (input r) environment)
      (Wave3GCompactProbeBook.packed r.fields r.probes) 4 :=
    Within.arg.right.left
  have hSlot := slotExplicit_counted r environment
  have hBank := read_bank (fun i => vec (fun j => item (r.probes i j))) r.field
  exact (hBank.run hBook hSlot).mono (by omega)

private def selectExplicit : T :=
  T.arg.fst.mk (vectorExplicit.mk T.arg.snd.snd)

@[expose] noncomputable def selectExplicitFee (r : Request) : ℕ :=
  access r.slots + 15 * r.archive.field.size + 65

private theorem selectExplicit_counted (r : Request) (environment : T) :
    Within selectExplicit (.pair (input r) environment) (selectedInput r)
      (selectExplicitFee r) := by
  have hArch : Within T.arg.fst (.pair (input r) environment) r.archive.tree 3 :=
    Within.arg.left
  have hCnt : Within T.arg.snd.snd (.pair (input r) environment) (num r.count) 4 :=
    Within.arg.right.right
  have hVec := vectorExplicit_counted r environment
  exact (hArch.mk (hVec.mk hCnt)).mono (by unfold selectExplicitFee; omega)

/-! ### Post-Selection Character Parity on `selectedRoom` (Zero `r.slots`) -/

private theorem selectedCountSmall : Small selectedRoom Request.count :=
  Small.scale.mono (fun r => by unfold selectedRoom; omega)

private theorem selectedArchive : Fast selectedInput selectedRoom (fun r => r.archive.tree) :=
  (Fast.input (e := selectedInput) (w := selectedRoom)).left

private theorem selectedField : Num selectedInput selectedRoom (fun r => r.archive.field) :=
  ⟨Small.scale.mono (fun r => by unfold selectedRoom; omega), selectedArchive.left.left⟩

private theorem firstFast : Num selectedInput selectedRoom (fun r => r.archive.point.1) :=
  ⟨Small.scale.mono (fun r => by unfold selectedRoom; omega), selectedArchive.left.right.left.left⟩

private theorem secondFast : Num selectedInput selectedRoom (fun r => r.archive.point.2) :=
  ⟨Small.scale.mono (fun r => by unfold selectedRoom; omega), selectedArchive.left.right.left.right⟩

private theorem selectedCount : Num selectedInput selectedRoom Request.count :=
  Num.of_small selectedCountSmall ((Fast.input (e := selectedInput) (w := selectedRoom)).right.right)

private abbrev ProbeIndex := Index Request.count
private abbrev pIn := rowIn selectedInput Request.count
private abbrev pRoom := fun u : ProbeIndex => selectedRoom u.1

private theorem indexedBase : Fast pIn pRoom (fun u => selectedInput u.1) :=
  (Fast.input (e := pIn) (w := pRoom)).left

private theorem indexedNumber : Num pIn pRoom (fun u => u.2.val) := by
  have len : Small pRoom (fun u : ProbeIndex => u.2.val) :=
    (selectedCountSmall.pull (fun u : ProbeIndex => u.1)).mono (fun u => u.2.isLt.le)
  exact Num.of_small len ((Fast.input (e := pIn) (w := pRoom)).right)

private theorem indexedProbe : Fast pIn pRoom (fun u => itemAt u.1 u.2) :=
  BitYProbeCount.request indexedBase.right.left indexedNumber.fast
    ((accessSmall selectedCountSmall).pull (fun u : ProbeIndex => u.1))
    (fun u => read_vec (itemAt u.1) u.2)

private theorem indexedModulus : BitYPre.Modulus pIn pRoom (fun u => prime u.1 u.2) := by
  refine ⟨fun u => (u.1.probes u.1.field u.2).val.prime.one_lt, ⟨?_, indexedProbe.left⟩⟩
  apply Small.scale.mono
  intro u
  have seen : (prime u.1 u.2).size ∈ List.ofFn (fun j => (prime u.1 j).size) :=
    List.mem_ofFn.mpr ⟨u.2, rfl⟩
  have le := List.single_le_sum (fun a _ => Nat.zero_le a) _ seen
  unfold pRoom selectedRoom
  omega

private theorem indexedRoot : BitYPre.Coeff pIn pRoom (fun u => prime u.1 u.2) (fun u => root u.1 u.2) :=
  ⟨indexedProbe.right.right.left⟩

private theorem charsFast :
    Fast selectedInput selectedRoom (fun r => BitYFlag.pack Column.code (characters r)) := by
  simp only [characters, BitYFlag.pack, List.map_ofFn]
  apply tabulate _ selectedCount selectedCountSmall
  have field := selectedField.bind (fun u : ProbeIndex => u.1) indexedBase
  have a := firstFast.bind (fun u : ProbeIndex => u.1) indexedBase
  have b := secondFast.bind (fun u : ProbeIndex => u.1) indexedBase
  exact BitYFlag.item (BitYFlag.pairing (.const 2) (BitYFlag.pairing field indexedNumber))
    (BitYFlag.digit (BitYFlag.test indexedModulus indexedRoot a b))

@[expose] noncomputable def prepared (r : Request) : BandArchiveIdealParityCm.Request := ⟨r.archive, characters r⟩

theorem prepareSelected :
    Fast selectedInput selectedRoom (fun r => BandArchiveIdealParityCm.input (prepared r)) :=
  selectedArchive.pair charsFast

@[expose] noncomputable def selectProgram : T := BitYSeed.body selectedFast

/-- The field selector runs once per entered archive, before iterating
over the selected compact vector. -/
theorem select_counted (r : Request) (environment : T) :
    Within selectProgram (.pair (input r) environment) (selectedInput r)
      ((room r + 2) ^ BitYSeed.exp selectedFast) :=
  BitYSeed.priced selectedFast r environment

noncomputable def prepareProgram : T :=
  .app (.lam (BitYSeed.body prepareSelected)) selectExplicit

@[expose] noncomputable def prepareFee (r : Request) :=
  selectExplicitFee r + (selectedRoom r + 2) ^ BitYSeed.exp prepareSelected + 5

theorem prepareFee_le (r : Request) :
    prepareFee r ≤
      access r.slots + 15 * r.archive.field.size +
        (selectedRoom r + 2) ^ BitYSeed.exp prepareSelected + 70 := by
  unfold prepareFee selectExplicitFee
  omega

theorem prepare_counted (r : Request) (environment : T) :
    Within prepareProgram (.pair (input r) environment)
      (BandArchiveIdealParityCm.input (prepared r)) (prepareFee r) := by
  have hSel := selectExplicit_counted r environment
  have hPrep := BitYSeed.priced prepareSelected r
    (.pair (BitYSeed.body prepareSelected) (.pair (input r) environment))
  exact (Within.app Within.lam hSel hPrep).mono (by unfold prepareFee; omega)

noncomputable def treeProgram : T :=
  .app (.lam BandArchiveIdealParityCm.treeProgram) prepareProgram

@[expose] noncomputable def visits (r : Request) := prepareFee r + BandArchiveIdealParityCm.visits (prepared r) + 2

@[expose] noncomputable def row (r : Request) : List ℕ :=
  BandArchiveRationalParityCm.codes (BandArchiveIdealParityCm.prepared (prepared r))

theorem counted (r : Request) (env : T) :
    Within treeProgram (.pair (input r) env) (BitYPrivate.listTree num (row r)) (visits r) := by
  exact (Within.app Within.lam (prepare_counted r env) (BandArchiveIdealParityCm.counted (prepared r)
    (.pair BandArchiveIdealParityCm.treeProgram (.pair (input r) env)))).mono (by unfold visits; omega)

noncomputable def producer : T := .pair (.mk treeProgram (.literal (.bit false))) .nil
noncomputable def block := TreeIO.body producer

noncomputable def price (r : Request) :=
  TreeIO.bill producer (input r) (BitYPrivate.listTree num (row r)) false (visits r + 2)

/-- Compute the actual probe bits and output strictly ordered,
duplicate-free common parity labels for the reached archive. -/
theorem physical (r : Request) :
    block.Exec (TreeIO.state (input r) true)
      (TreeIO.state (BitYPrivate.listTree num (row r)) false) (price r) ∧ (row r).Pairwise (· < ·) :=
  ⟨TreeIO.one (Call.body (((counted r _).mk Within.literal).mono (by omega))),
    BandArchiveRationalParityCm.sorted _⟩

end BandArchiveCharacterParityCm

#print axioms BandArchiveCharacterParityCm.prepareFee_le
#print axioms BandArchiveCharacterParityCm.prepare_counted
#print axioms BandArchiveCharacterParityCm.character_negative
#print axioms BandArchiveCharacterParityCm.physical
