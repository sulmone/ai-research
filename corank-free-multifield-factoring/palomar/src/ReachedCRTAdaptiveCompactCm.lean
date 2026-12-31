/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedCRTAdaptiveReblockCm
public import ExpandedRadixRecoveryCm
public import WideRetimedMainQueueCm
public import NarrowGroupedPassCm
public import BitTapeDFSReverse
public import BitTapeFairPrefix
import all BitTapeDFSReverse
import all BitTapeFairPrefix
import all NarrowCensusFieldsCm

@[expose] public section

/-! Connect the finite reblocking theorem to the real Compact flag.
Public subcalls can be mounted on distinct private stores using only the
local public projection, without reading the other registers. -/
noncomputable section
namespace ReachedCRTAdaptiveCompactCm

open BitTape FairStoppedSuffix FairStoppedSuffix.Reader
open AdaptiveClassDraw (Plan ideal)
open ReachedPrivatePlanAgreement (fixed)
open ReachedProductMeanDraft (avg)
open PrivateVirtualUniform (indicator)
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open KalaiCompositeAmbient (endpointClasses)
open ReachedCRTAdaptiveReblockCm (Draws plan_half)
open ReachedNarrowCRTPhysicalCm (Receipt receipt_half)
open ReachedNarrowCRTFibreCm (wins)
open ReachedBandPrivateDriverCm (Tape)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off drawSub)
open scoped Classical

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 130000

private def suffix (fair : Stream) (used cap : ℕ) : List Bool :=
  BitZFair.readPrefix (cap-used) (Fair.drop used fair)

private theorem extended {fair : Stream} {coins : List Bool} {cap : ℕ}
    (fits : coins.length≤cap) (covered : Draw.Covers fair 0 coins) :
    let word := coins++suffix fair coins.length cap
    Draw.Covers fair 0 word ∧ word.length=cap := by
  intro word
  refine ⟨Draw.covers_append.mpr ⟨covered,?_⟩,?_⟩
  · rw [Nat.zero_add]
    apply (Fair.covers_drop coins.length 0 fair _).mp
    rw [suffix,BitZFair.readPrefix,Fair.covers_ofFn]
    funext i
    simp only [Fair.drop,BitZFair.cut,Nat.zero_add]
  · simp only [word,List.length_append,suffix,BitZFair.readPrefix,List.length_ofFn]
    exact Nat.add_sub_of_le fits

/-- Equal fair suffixes at possibly different physical cursors induce
one exact reached public output and one consumed bit string. -/
theorem at_cursors {I A : Type} (P : Draw.Block I) {input a b : Store I Cell}
    {coinsA coinsB : List Bool} {usedA usedB p q : ℕ} {w v : Stream}
    (left : P.Exec input a coinsA usedA) (right : P.Exec input b coinsB usedB)
    (ca : Draw.Covers w p coinsA) (cb : Draw.Covers v q coinsB)
    (common : Fair.drop p w=Fair.drop q v) (observe : Store I Cell→A) :
    observe a=observe b ∧ coinsA=coinsB := by
  let fair := Fair.drop p w
  let cap := max coinsA.length coinsB.length
  have haa : Draw.Covers fair 0 coinsA :=
    (Fair.covers_drop p 0 w coinsA).mpr (by simpa only [Nat.add_zero] using ca)
  have hbb : Draw.Covers fair 0 coinsB := by
    change Draw.Covers (Fair.drop p w) 0 coinsB
    rw [common,Fair.covers_drop,Nat.add_zero]
    exact cb
  obtain ⟨la,alen⟩ := extended (cap:=cap) (le_max_left _ _) haa
  obtain ⟨lb,blen⟩ := extended (cap:=cap) (le_max_right _ _) hbb
  have word := Draw.covers_eq la lb (alen.trans blen.symm)
  obtain ⟨eq,tail⟩ := ReachedPublicBlockReaderCm.same_leaf P left right word observe
  rw [tail] at word
  exact ⟨eq,List.append_cancel_right word⟩

/-- The actual mounted public callback follows one trace on both stores.
Every port outside the link retains the corresponding original value. -/
theorem mounted {I J : Type} [Fintype I] (link : Link I J) (slot : I → J)
    (ports : ∀ i, link.toSlot i = some (slot i))
    {B : Draw.Block I} {input output : Store I Cell} {coins : List Bool} {work : ℕ}
    (ran : B.Exec input output coins work) (a b : Store J Cell)
    (common : ∀ i, input i=a (slot i) ∧ a (slot i)=b (slot i)) :
    (link.drawSub B).Exec a (overlay link a output) coins work ∧
    (link.drawSub B).Exec b (overlay link b output) coins work ∧
    (∀ i, overlay link a output (slot i)=overlay link b output (slot i)) ∧
    (∀ j, link.fromSlot j=none →
      overlay link a output j=a j ∧ overlay link b output j=b j) := by
  refine ⟨drawSub link slot ports ran (fun i=>(common i).1), ?_, ?_, ?_⟩
  · exact drawSub link slot ports ran (fun i=>(common i).1.trans (common i).2)
  · intro i
    exact (overlay_at link a output (ports i)).trans (overlay_at link b output (ports i)).symm
  · intro j hidden
    exact ⟨overlay_off link a output hidden, overlay_off link b output hidden⟩

/-- A second reached public block starts on the unread suffix of the
first. The reader binds these executions with their exact measured cuts. -/
theorem successive {I J A C : Type} {P : Draw.Block I} {Q : A → Draw.Block J}
    {input output : Store I Cell} {coins1 : List Bool} {work1 cap1 : ℕ}
    (ran1 : P.Exec input output coins1 work1) (fit1 : work1≤cap1)
    (observe1 : Store I Cell → A) (input2 : A → Store J Cell)
    {output2 : Store J Cell} {coins2 : List Bool} {work2 cap2 : ℕ}
    (ran2 : (Q (observe1 output)).Exec (input2 (observe1 output)) output2 coins2 work2)
    (fit2 : work2≤cap2) (observe2 : Store J Cell → C) (tail : List Bool) :
    let r := ReachedPublicBlockReaderCm.reader P input cap1 observe1
    let k := fun leaf : Option A => match leaf with
      | none => Reader.done none
      | some a => ReachedPublicBlockReaderCm.reader (Q a) (input2 a) cap2 observe2
    (r.bind k).read (coins1++(coins2++tail))=some (some (observe2 output2),tail) := by
  intro r k
  rw [Reader.execute_bind]
  have first : r.read (coins1++(coins2++tail))=some (some (observe1 output),coins2++tail) :=
    ReachedPublicBlockReaderCm.replay P ran1 cap1 fit1 observe1 (coins2++tail)
  rw [first]
  exact ReachedPublicBlockReaderCm.replay (Q (observe1 output)) ran2 cap2 fit2 observe2 tail

/-- The retimed wide queue replays from its public pending primes, field
packet and ordinal. Its reached signed reply archive is a public leaf. -/
theorem wide {N W addrW ordinal algCost occurrence : ℕ} {c : RelaxedDispatchCm.Mount N}
    (ready : RelaxedDispatchCm.Mount.Ready c W)
    (reportBound : ∀ R,c.field.Active R → RelaxedDescentCm.reportUnit c W *
      LateInternalGatePrices.genus R.child≤algCost)
    {targets : List ℕ} {left right : List BitXCode.T} {fairLeft fairRight : Stream}
    {coinsLeft coinsRight : List Bool} {workLeft workRight : ℕ}
    (a : WideRetimedMainQueueCm.Trace c addrW W algCost occurrence ordinal targets left fairLeft coinsLeft workLeft)
    (b : WideRetimedMainQueueCm.Trace c addrW W algCost occurrence ordinal targets right fairRight coinsRight workRight)
    (same : fairLeft=fairRight) (prior : List Cell) :
    (Packing.batch id left).reverse=(Packing.batch id right).reverse ∧ coinsLeft=coinsRight := by
  obtain ⟨ca,aa⟩ := WideAuxJobQueueCm.reached
    (WideRetimedMainQueueCm.physical ready algCost occurrence reportBound a) prior
  obtain ⟨cb,bb⟩ := WideAuxJobQueueCm.reached
    (WideRetimedMainQueueCm.physical ready algCost occurrence reportBound b) prior
  obtain ⟨ledger,coins⟩ := at_cursors _ aa bb ca cb (congrArg (Fair.drop 0) same)
    (fun m=>m Packing.Queue.Reg.rev)
  exact ⟨List.append_cancel_right ledger,coins⟩

/-- The actual paid grouped pass replays from the same public framed
request tape, cap and prior archive, even at different enclosing cursors. -/
theorem narrow {N cap M : ℕ} {entry : BitXCode.T} {bulk : Bool} {gs : List (NarrowAddressRunsCm.Group N)}
    (groups : NarrowAddressRunsCm.Valid none gs)
    (fits : NarrowGroupedPassCm.frameFits cap M (NarrowAddressRunsCm.joined gs))
    {left right : List Cell} {fairLeft fairRight : Stream}
    {coinsLeft coinsRight : List Bool} {workLeft workRight : ℕ}
    (a : NarrowGroupQueueCm.Trace entry bulk cap gs left fairLeft coinsLeft workLeft)
    (b : NarrowGroupQueueCm.Trace entry bulk cap gs right fairRight coinsRight workRight)
    (same : fairLeft=fairRight) (prior : List Cell) :
    left=right ∧ coinsLeft=coinsRight := by
  obtain ⟨aa,ca⟩ := NarrowGroupedPassCm.reached prior groups fits a
  obtain ⟨bb,cb⟩ := NarrowGroupedPassCm.reached prior groups fits b
  obtain ⟨ledger,coins⟩ := at_cursors _ aa bb ca cb (congrArg (Fair.drop 0) same)
    (fun m=>m NarrowGroupedPassCm.output)
  exact ⟨List.append_cancel_right ledger,coins⟩

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]

/-- Use the comparison flag of the actual Compact output at each public
leaf. The bounded plan correspondence can account for an earlier factor. -/
theorem compact_plan_half {A : Type*} {E : Type} [Fintype E] [Nonempty E]
    (start : Classes u v) (coordinate : Classes u v ≃ E) (plan : Plan E raw)
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (budget : ℕ)
    (visible : Draws u v raw → Reader A) (admitted : Draws u v raw → A → Prop)
    (out : Draws u v raw → A → Store Tape Cell) (cap : Draws u v raw → ℕ)
    (fits : ∀ t, (visible (endpointClasses start t)).depth≤cap t ∧
      (fixed plan (coordinate ∘ t)).depth≤cap t)
    (published : ∀ t bits, bits.length=cap t →
      ∀ a tail, (visible (endpointClasses start t)).read bits=some (a,tail) →
        admitted (endpointClasses start t) a ∧ wins (out t a) →
          ∃ rest, (fixed plan (coordinate ∘ t)).read bits=some (true,rest))
    (receipts : ∀ ends : Draws u v raw,
      ∀ [Nonempty (Wave3GCRTEndpointCertificate.Fibre start ends)],
      ∀ a, admitted ends a → Nonempty (Receipt start ends budget (fun t=>out (fun i=>(t i).val) a))) :
    (1/2:ℝ)*avg (fun t=>(visible (endpointClasses start t)).mean
      (fun a=>indicator (admitted (endpointClasses start t) a))) ≤ ideal plan := by
  apply plan_half start coordinate plan visible admitted (fun t a=>wins (out t a)) cap fits published
  intro ends finite live a accepted
  obtain ⟨receipt⟩ := @receipts ends live a accepted
  exact receipt_half start odd cop budget _ receipt

end ReachedCRTAdaptiveCompactCm

#print axioms ReachedCRTAdaptiveCompactCm.at_cursors
#print axioms ReachedCRTAdaptiveCompactCm.mounted
#print axioms ReachedCRTAdaptiveCompactCm.successive
#print axioms ReachedCRTAdaptiveCompactCm.wide
#print axioms ReachedCRTAdaptiveCompactCm.narrow
#print axioms ReachedCRTAdaptiveCompactCm.compact_plan_half
