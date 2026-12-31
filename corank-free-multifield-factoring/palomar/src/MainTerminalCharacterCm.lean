/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTerminalSurveyFormatCm
public import Wave3GCompactProbeBook
public import BitYFlagPower
import all BitYFlagPower
import all MainTerminalSurveyFormatCm
import all LedgerSelectedRowsCm

public section

/-! Select the compact probe vector for the resident field once and
sum each probe's Euler-test bit over the actual returned word. -/
noncomputable section
namespace MainTerminalCharacterCm

open BitTape BitXCode BitYCost
open BitYFeasible (Fast Num Small Index)
open BitYProbeCount (rowIn tabulate)
open BitYFlag (Atoms)
open BitYPre (Modulus Coeff)
open NativeMixedLedger (FieldSlot slotID)
open NativeInitializedField (Proposal)
open BitTape.Probe.Cache (item vec read_bank read_vec)
open MainInternalRequestLoop (Word Atom)
open BitTape.Private.Log (wordTree word_repr)
open Wave3GCRTParityLabels (Column code isAlgebraic)
open SparseParityRuns (Entry)
open MainTerminalSurveyFormatCm (Key)

set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 2400000

structure Source where
  N : ℕ
  slots : ℕ
  degree : FieldSlot slots → ℕ
  fields : ∀ i, Proposal N (degree i)
  probes : LateUniformProbeFamily.Tuple fields
  key : Key
  field : FieldSlot slots
  sameField : key.occurrence = slotID field

@[expose] def Source.count (s : Source) := NativeProbeIdealField.count (s.fields s.field)
@[expose] def Source.book (s : Source) := Wave3GCompactProbeBook.packed s.fields s.probes
@[expose] def Source.vector (s : Source) := vec (fun j => item (s.probes s.field j))

structure Input where
  source : Source
  word : Word

@[expose] def prime (r : Input) (j : Fin r.source.count) : ℕ := (r.source.probes r.source.field j).val.p

@[expose] def root (r : Input) (j : Fin r.source.count) : ZMod (prime r j) :=
  (r.source.probes r.source.field j).val.r

@[expose] def atomBit (r : Input) (j : Fin r.source.count) (a : Atom) : ZMod 2 :=
  if LiteralPublicFlags.probeBit ((a.point.1 : ZMod (prime r j)) - (a.point.2 : ZMod (prime r j)) * root r j)
  then 1 else 0

@[expose] def characters (r : Input) : List (Entry Column) :=
  List.ofFn fun j => (.character r.source.key.occurrence j.val, (r.word.map (atomBit r j)).sum)

@[expose] def formatted (r : Input) : MainTerminalSurveyFormatCm.Row := ⟨r.source.key, r.word, characters r⟩

theorem same_occurrence (r : Input) {e : Entry Column} (mem : e ∈ characters r) :
    ∃ j, e.1 = .character (slotID r.source.field) j := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
  exact ⟨j.val, by simp [r.source.sameField]⟩

theorem other_only (r : Input) {e : Entry Column}
    (mem : e ∈ (MainTerminalSurveyFormatCm.request (formatted r)).other) : isAlgebraic e.1 := by
  change e ∈ MainTerminalSurveyFormatCm.ideals (formatted r) ++ characters r at mem
  rcases List.mem_append.mp mem with ideal | character
  · obtain ⟨a, _, member⟩ := List.mem_flatMap.mp ideal
    obtain ⟨⟨p,k⟩, _, rfl⟩ := List.mem_map.mp member
    trivial
  · obtain ⟨j, hit⟩ := same_occurrence r character
    rw [hit]
    trivial

@[expose] def binary (r : Input) : T :=
  .pair r.source.key.tree (.pair (wordTree r.word) (.pair r.source.book (num r.source.count)))

@[expose] def selected (r : Input) : T :=
  .pair r.source.key.tree (.pair (wordTree r.word) (.pair r.source.vector (num r.source.count)))

@[expose] def weight (r : Input) : ℕ :=
  r.source.key.occurrence.size + (BitFlagScan.walk BitFlagScan.atom r.word).bits +
    r.source.slots + r.source.count + (List.ofFn fun j => (prime r j).size).sum + 1

/-- Slot-free post-selection weight (zero `r.source.slots`). -/
@[expose] def selectedWeight (r : Input) : ℕ :=
  r.source.key.occurrence.size + (BitFlagScan.walk BitFlagScan.atom r.word).bits +
    r.source.count + (List.ofFn fun j => (prime r j).size).sum + 1

/-! ### Explicit Linear-Access Field Vector Selector (`selectExplicit`) -/

private theorem pred_visit_local {A ρ : T} {a h : ℕ} (arg : Within A ρ (num a) h) :
    Within (.app predCode A) ρ (num (a - 1)) (h + 15 * a.size + 6) := by
  obtain ⟨i, le, ev⟩ := arg
  obtain ⟨c, hc, run⟩ := BitYArithmetic.pred_counted ev
  exact ⟨c, by omega, run⟩

private def slotExplicit : T :=
  let fld := T.arg.fst.fst
  .branch fld (.literal .nil) (.mk (.app predCode fld) (.literal .nil))

private theorem slotExplicit_counted (r : Input) (environment : T) :
    Within slotExplicit (.pair (binary r) environment) (BitYFamily.slot r.source.field)
      (15 * r.source.key.occurrence.size + 25) := by
  have hFld : Within T.arg.fst.fst (.pair (binary r) environment) (num r.source.key.occurrence) 4 :=
    Within.arg.left.left
  rw [r.source.sameField] at hFld ⊢
  cases h : r.source.field with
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
  .app T.arg.snd.snd.fst slotExplicit

private theorem vectorExplicit_counted (r : Input) (environment : T) :
    Within vectorExplicit (.pair (binary r) environment) r.source.vector
      (BitYProbeCount.access r.source.slots + 15 * r.source.key.occurrence.size + 50) := by
  have hBook : Within T.arg.snd.snd.fst (.pair (binary r) environment) r.source.book 5 :=
    Within.arg.right.right.left
  have hSlot := slotExplicit_counted r environment
  have hBank := read_bank (fun i => vec (fun j => item (r.source.probes i j))) r.source.field
  exact (hBank.run hBook hSlot).mono (by omega)

def selectExplicit : T :=
  T.arg.fst.mk (T.arg.snd.fst.mk (vectorExplicit.mk T.arg.snd.snd.snd))

theorem selectExplicit_counted (r : Input) (environment : T) :
    Within selectExplicit (.pair (binary r) environment) (selected r)
      (BitYProbeCount.access r.source.slots + 15 * r.source.key.occurrence.size + 75) := by
  have hKey : Within T.arg.fst (.pair (binary r) environment) r.source.key.tree 3 :=
    Within.arg.left
  have hWrd : Within T.arg.snd.fst (.pair (binary r) environment) (wordTree r.word) 4 :=
    Within.arg.right.left
  have hCnt : Within T.arg.snd.snd.snd (.pair (binary r) environment) (num r.source.count) 5 :=
    Within.arg.right.right.right
  have hVec := vectorExplicit_counted r environment
  exact (hKey.mk (hWrd.mk (hVec.mk hCnt))).mono (by omega)

/-! ### Post-Selection Character Parity on `selectedWeight` (Zero `r.source.slots`) -/

private theorem selectedCountSmall : Small selectedWeight (fun r => r.source.count) :=
  Small.scale.mono (fun r => by unfold selectedWeight; omega)

private theorem accessSmall {S : Type} {w f : S → ℕ} (h : Small w f) :
    Small w (fun s => BitYProbeCount.access (f s)) :=
  h.mul (((Small.const 15).mul h.bits).add (.const 30))

private abbrev Probe := Index (fun r : Input => r.source.count)
private abbrev inProbe := rowIn selected (fun r : Input => r.source.count)
private abbrev wProbe := fun j : Probe => selectedWeight j.1

private theorem indexNum : Num inProbe wProbe (fun j => j.2.val) :=
  Num.of_small ((selectedCountSmall.pull (fun j : Probe => j.1)).mono (fun j => j.2.isLt.le))
    (Fast.input (e := inProbe) (w := wProbe)).right

private theorem probeBase : Fast inProbe wProbe (fun j => selected j.1) :=
  (Fast.input (e := inProbe) (w := wProbe)).left

private theorem component : Fast inProbe wProbe (fun j => item (j.1.source.probes j.1.source.field j.2)) :=
  BitYProbeCount.request probeBase.right.right.left indexNum.fast
    ((accessSmall selectedCountSmall).pull (fun j : Probe => j.1))
    (fun j => read_vec (fun i => item (j.1.source.probes j.1.source.field i)) j.2)

private theorem pMod : Modulus inProbe wProbe (fun j => prime j.1 j.2) := by
  refine ⟨fun j => (j.1.source.probes j.1.source.field j.2).val.prime.one_lt, ⟨?_, component.left⟩⟩
  apply Small.scale.mono
  intro j
  have member : (prime j.1 j.2).size ∈ List.ofFn (fun i => (prime j.1 i).size) :=
    List.mem_ofFn.mpr ⟨j.2, rfl⟩
  have bound := List.single_le_sum (fun a _ => Nat.zero_le a) _ member
  unfold wProbe selectedWeight
  omega

private theorem pRoot : Coeff inProbe wProbe (fun j => prime j.1 j.2) (fun j => root j.1 j.2) :=
  ⟨component.right.right.left⟩

private theorem pWord : Atoms inProbe wProbe (fun j => j.1.word) := by
  refine ⟨fun j => ?_, _, probeBase.right.left, fun j => word_repr j.1.word⟩
  unfold wProbe selectedWeight
  omega

private theorem parity : BitYFlag.Bit inProbe wProbe (fun j => (j.1.word.map (atomBit j.1 j.2)).sum) := by
  apply BitYFlag.sum pWord.seq (fun j => atomBit j.1 j.2)
  have point := BitYFlag.point pWord
  exact BitYFlag.digit (BitYFlag.test
    ⟨fun j => pMod.large j.src, BitYFlag.Link.number pMod.num⟩
    ⟨BitYFlag.Link.lift pRoot.fast⟩ point.1 point.2)

private theorem charFast : Fast selected selectedWeight (fun r => BitYFlag.pack code (characters r)) := by
  simp only [characters, BitYFlag.pack, List.map_ofFn]
  have countNum : Num selected selectedWeight (fun r => r.source.count) :=
    Num.of_small selectedCountSmall (Fast.input (e := selected) (w := selectedWeight)).right.right.right
  have field : Num inProbe wProbe (fun j => j.1.source.key.occurrence) :=
    ⟨Small.scale.mono (fun r => by unfold wProbe selectedWeight; omega), probeBase.left.left⟩
  apply tabulate _ countNum selectedCountSmall
  exact BitYFlag.item ((BitYFlag.pairing (.const 2) (BitYFlag.pairing field indexNum)).add (.const 1)) parity

theorem selectedOutputFast :
    Fast selected selectedWeight (fun r => MainTerminalSurveyFormatCm.input (formatted r)) :=
  (Fast.input (e := selected) (w := selectedWeight)).left.pair
    ((Fast.input (e := selected) (w := selectedWeight)).right.left.pair charFast)

@[expose] def selectedOutExp : ℕ := BitYSeed.exp selectedOutputFast

def program : T := .pair (.app (.lam (BitYSeed.body selectedOutputFast)) selectExplicit) .nil

@[expose] def visits (r : Input) : ℕ :=
  BitYProbeCount.access r.source.slots + 15 * r.source.key.occurrence.size +
    (selectedWeight r + 2) ^ selectedOutExp + 80

theorem visits_le (r : Input) :
    visits r ≤
      BitYProbeCount.access r.source.slots + 15 * r.source.key.occurrence.size +
        (selectedWeight r + 2) ^ selectedOutExp + 80 :=
  le_rfl

theorem counted (r : Input) :
    Call program (binary r) (MainTerminalSurveyFormatCm.input (formatted r)) (visits r) := by
  apply Call.body
  let env := TreeIO.frame program.left (binary r) .nil
  have hSel := selectExplicit_counted r (.pair program.left .nil)
  have hOut := BitYSeed.priced selectedOutputFast r (.pair (BitYSeed.body selectedOutputFast) env)
  exact (Within.app Within.lam hSel hOut).mono (by unfold visits selectedOutExp; omega)

end MainTerminalCharacterCm

#print axioms MainTerminalCharacterCm.same_occurrence
#print axioms MainTerminalCharacterCm.other_only
#print axioms MainTerminalCharacterCm.visits_le
#print axioms MainTerminalCharacterCm.counted
