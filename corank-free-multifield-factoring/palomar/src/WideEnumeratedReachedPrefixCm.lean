/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideEnumeratedContextWireCm
public import WideDirectFixedPrefixCm

public section

/-! Install the reached wide context on the actual queue register,
then run its direct callback and fixed literal exporter. -/
noncomputable section
namespace WideEnumeratedReachedPrefixCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open ExpandedRadixRecoveryCm (injection)
open WideAuxNumericScheduleCm (Rates)
abbrev Input := WideReachedContextCodecCm.Input
open WideDirectContextBlockCm (mounted)
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open WideReachedQueueBookCm (Book outcome)
open WideReachedQueueArchiveCm (Item items certificates rules)
open PrivateCompletionDictionaryCm (frames)
open WideReachedMainErasureCm (queueStart queueEnd exportStart exportEnd replyPort rulesPort certPort)

set_option maxRecDepth 40000
set_option maxHeartbeats 9500000
set_option synthInstance.maxSize 195000

abbrev Context := WideEnumeratedContextWireCm.Port
abbrev Prefix := WideDirectFixedPrefixCm.Port
abbrev Port := Context ⊕ Prefix

local instance : DecidableEq Port := Classical.decEq _
local instance : DecidableEq Prefix := Classical.decEq _

@[expose] def bank (left : Store Context Cell) (right : Store Prefix Cell) : Store Port Cell := Sum.elim left right

@[expose] def queueCtx : Prefix := .inl (.inr .ctx)
@[expose] def rawPort : Port := .inr replyPort
@[expose] def rulePort : Port := .inr rulesPort
@[expose] def certificatePort : Port := .inr certPort

@[expose] def vacant (q : Store Prefix Cell) : Store Prefix Cell := fun i=>if i=queueCtx then [] else q i

private def sourceLink := injection (J:=Port) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def prefixLink := injection (J:=Port) Sum.inr (fun _ _ h=>Sum.inr.inj h)
private def copy := Block.copy (.inl WideEnumeratedContextWireCm.contextAt : Port) (.inr queueCtx) (by nofun)

def prepare := (sourceLink.subcall WideEnumeratedContextWireCm.block).seq copy
def block := prepare.draw.seq (prefixLink.drawSub WideDirectFixedPrefixCm.block)

@[expose] def prepareFee (r : Rates) (q : ProbePlanNumbersCm.Query) (x : Input) (u : T) :=
  WideEnumeratedContextWireCm.fee r q x u+1+
    (3*(tape (WideReachedContextCodecCm.output r x)).length+4)

private theorem saved (r : Rates) (plan : List Cell) (x : Input) (wide : Store WideDirectContextWireCm.Wide Cell)
    (q : Store Prefix Cell) (read : q queueCtx=tape (WideReachedContextCodecCm.output r x)) :
    copy.Exec (bank (WideEnumeratedContextWireCm.done r wide x plan) (vacant q))
      (bank (WideEnumeratedContextWireCm.done r wide x plan) q)
      (3*(tape (WideReachedContextCodecCm.output r x)).length+4) := by
  apply Block.copy_exec _ _ (by nofun) rfl
  · simp [bank,vacant]
  · exact read
  · rintro (i|i) off
    · rfl
    · have dis : i≠queueCtx := fun eq=>off (congrArg Sum.inr eq)
      simp only [bank,Sum.elim_inr,vacant,ite_eq_right dis]

theorem prepared (r : Rates) (q : ProbePlanNumbersCm.Query) (x : Input) (u : T) (wide : Store WideDirectContextWireCm.Wide Cell)
    (target : Store Prefix Cell)
    (geometry : wide WideDirectContextWireCm.geometryAt=tape (WideDirectContextBlockCm.payload x u))
    (archive : wide WideDirectContextWireCm.rowsAt=tape (WideReachedResidentRowCm.entry x.row))
    (ctx : target queueCtx=tape (WideReachedContextCodecCm.output r x)) :
    let plan := WideEnumeratedContextWireCm.saved q r
    prepare.Exec
      (bank (WideEnumeratedContextWireCm.start wide x plan) (vacant target))
      (bank (WideEnumeratedContextWireCm.done r wide x plan) target) (prepareFee r q x u) := by
  intro plan
  have setup := sourceLink.subrun (WideEnumeratedContextWireCm.reached r q wide x u geometry archive)
    (m:=bank (WideEnumeratedContextWireCm.start wide x plan) (vacant target))
    (s:=bank (WideEnumeratedContextWireCm.done r wide x plan) (vacant target))
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) off
      · cases (off.symm.trans (sourceLink.forward i (.inl i) rfl))
      · rfl)
  exact setup.seq (saved r plan x wide target ctx)

theorem reached (r : Rates) (q : ProbePlanNumbersCm.Query) (x : Input) (u : T) (wide : Store WideDirectContextWireCm.Wide Cell)
    (geometry : wide WideDirectContextWireCm.geometryAt=tape (WideDirectContextBlockCm.payload x u))
    (archive : wide WideDirectContextWireCm.rowsAt=tape (WideReachedResidentRowCm.entry x.row))
    (W algCost : ℕ) (sized : (mounted r x).field.Bound W) (child : 3*x.row.N.size+1≤W)
    (reports : ∀ R,(mounted r x).field.Active R → WideDirectDescentCm.reportUnit (mounted r x) W*
      LateInternalGatePrices.genus R.child≤algCost)
    (source : Store WideMainDemandCm.Base Cell) (main : List (Record x.row.N))
    (mask : Store WideQualifiedMaskCm.Port Cell) (lo hi firstLo firstHi B K : ℕ)
    (sourceMain : source CappedPrivateDescendantBatchCm.descendantPort=(batch (mainFrame firstLo firstHi) main).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lo hi)≤K) (count : main.length.size≤K)
    (fitMain : ∀ a∈main,width (mainFrame firstLo firstHi a)≤K ∧ Survey.wr (mainKeys lo hi a)≤K ∧ mainFee lo hi a≤K)
    (fits : ∀ p∈WideMainDemandCm.primes lo hi main,p.size≤W)
    (fair : Stream) (b : Book (mounted r x) (WideMainDemandCm.primes lo hi main))
    (cover : Draw.Covers fair 0 (MainInternalFreshTape.toList _ b))
    (fitWide : ∀ y∈items x.row.occurrence x.row.ordinal (WideMainDemandCm.primes lo hi main)
      (outcome (mounted r x) (WideMainDemandCm.primes lo hi main) b),∀ form,y.room form≤B) :
    let plan := WideEnumeratedContextWireCm.saved q r
    let c := mounted r x
    let ps := WideMainDemandCm.primes lo hi main
    let xs := items x.row.occurrence x.row.ordinal ps (outcome c ps b)
    let before := WideReachedMainErasureCm.bank
      (queueStart c source lo hi x.row.occurrence x.row.ordinal) (exportStart []) mask
    let after := WideReachedMainErasureCm.bank
      (queueEnd c source lo hi x.row.occurrence x.row.ordinal main xs) (exportEnd xs) mask
    let last := bank (WideEnumeratedContextWireCm.done r wide x plan) after
    ∃ used left,
      MainInternalFreshTape.toList _ b=used++left ∧ Draw.Covers fair 0 used ∧
      block.Exec
        (bank (WideEnumeratedContextWireCm.start wide x plan) (vacant before))
        last used
        (prepareFee r q x u+1+WideDirectFixedPrefixCm.cap c W algCost x.row.occurrence x.row.ordinal
          lo hi firstLo firstHi B K main) ∧
      last rawPort=(batch Item.raw xs).reverse ∧
      last rulePort=OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree (rules xs) ∧
      last certificatePort=(frames (certificates xs)).reverse := by
  intro plan c ps xs before after last
  have setup := prepared r q x u wide before geometry archive rfl
  obtain ⟨used,left,work,join,covers,len,exactRun,bounded,raw,rules,cert,unchanged⟩ :=
    WideDirectFixedPrefixCm.reached (WideDirectContextBlockCm.ready r x W sized child)
      algCost x.row.occurrence x.row.ordinal reports source main mask lo hi firstLo firstHi B K sourceMain
      ctx count fitMain fits fair b cover fitWide
  have ran := prefixLink.drawRun bounded
    (m:=bank (WideEnumeratedContextWireCm.done r wide x plan) before) (s:=last)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|i) off
      · rfl
      · cases (off.symm.trans (prefixLink.forward i (.inr i) rfl)))
  exact ⟨used,left,join,covers,
    by simpa only [block,List.nil_append] using setup.draw.seq ran,raw,rules,cert⟩

end WideEnumeratedReachedPrefixCm

#print axioms WideEnumeratedReachedPrefixCm.reached
