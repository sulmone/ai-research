/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQueueCapCm
public import Batteries.Tactic.OpenPrivate
import all WideAuxSourceCm
public import WideAuxSignedCm
public import WideAuxJobInputCm
import all WideAuxJobQueueCm
import all WideAuxSignedCm
import all CappedPrivateDescendantDemandCm

@[expose] public section

/-! The queue administration is polynomial in the actual serialized
packets and the paid signed-word computation. The descent charge
remains additive. -/
noncomputable section
namespace WideQueueAdminScaleCm

open BitTape BitXCode BitTape.Packing BitTape.Private BitYFeasible
open TreeIO (width)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open RelaxedDispatchCm (Mount)
open private prepare from WideAuxSourceCm
open WideAuxSignedCm (close)
open WideAuxJobInputCm (code)
open private tick from WideAuxJobQueueCm

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

structure Input where
  N : ℕ
  c : Mount N
  addrW : ℕ
  occurrence : ℕ
  ordinal : ℕ
  p : ℕ
  reply : Outcome N Word

def field (s : Input) := WideAuxSourceCm.mount s.c.field s.occurrence
def context (s : Input) := WideAuxJobInputCm.context s.ordinal (field s)
def after (s : Input) := WideAuxJobInputCm.context (s.ordinal+1) (field s)
def label (s : Input) := RelaxedTerminalQueueCm.label s.p
def pairArg (s : Input) := T.pair (context s) (label s)
def callbackArg (s : Input) := WideAuxSourceCm.input s.c.field s.occurrence s.ordinal s.p
def descentArg (s : Input) := s.c.field.root s.p
def descentReply (s : Input) := Source.outTree s.reply
def closeArg (s : Input) := T.pair (descentReply s) (callbackArg s)
def reply (s : Input) := WideAuxSignedCm.output s.occurrence s.ordinal s.p s.reply
def formatFee (s : Input) := WideAuxSignedCm.fee s.occurrence s.p s.reply

def size (s : Input) :=
  s.addrW+s.ordinal.size+width (context s)+width (after s)+
  width (label s)+width (callbackArg s)+width (descentArg s)+
  width (descentReply s)+width (reply s)+formatFee s

theorem address_length (w p : ℕ) : (RelaxedTerminalQueueCm.records w [p]).length -
    ((segment (RelaxedTerminalQueueCm.label p)).length+1)=w+2 := by
  simp only [RelaxedTerminalQueueCm.records,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.length_append,TerminalLedgerCm.address,bits,low,List.length_map,digits_length,List.length_cons,List.length_nil]
  omega

theorem scale : Small size
    (fun s=>WideReachedQueueCapCm.overhead s.c s.addrW s.occurrence s.ordinal s.p s.reply) := by
  have widthPair : Small size (fun s=>width (pairArg s)) :=
    (Small.scale.add (Small.const 1)).mono (by intro s; simp only [pairArg,TreeIO.pair_width,size]; omega)
  have widthClose : Small size (fun s=>width (closeArg s)) :=
    (Small.scale.add (Small.const 1)).mono (by intro s; simp only [closeArg,TreeIO.pair_width,size]; omega)
  have widthCallback : Small size (fun s=>width (callbackArg s)) :=
    Small.scale.mono (by intro s; unfold size; omega)
  have widthDescent : Small size (fun s=>width (descentArg s)) :=
    Small.scale.mono (by intro s; unfold size; omega)
  have widthResult : Small size (fun s=>width (reply s)) :=
    Small.scale.mono (by intro s; unfold size; omega)
  have timeClose : Small size formatFee :=
    Small.scale.mono (by intro s; unfold size; omega)
  have before : Small size (fun s=>width (context s)) :=
    Small.scale.mono (by intro s; unfold size; omega)
  have next : Small size (fun s=>width (after s)) :=
    Small.scale.mono (by intro s; unfold size; omega)
  have timeTick : Small size (fun s=>15*s.ordinal.size+18) :=
    ((Small.const 15).mul Small.scale |>.add (Small.const 18)).mono (by
      intro s
      have h : s.ordinal.size≤ size s := by unfold size; omega
      omega)
  have header := TreeIO.small (b:=fun _=>true) code widthPair widthCallback (Small.const 18)
  have advance := TreeIO.small (b:=fun _=>false) tick before next timeTick
  have prepareBill := TreeIO.small (b:=fun _=>true) prepare widthCallback widthDescent (Small.const 30)
  have commitBill := TreeIO.small (b:=fun _=>false) close widthClose widthResult timeClose
  have linear : Small size (fun s=>30*size s+200) :=
    ((Small.const 30).mul Small.scale).add (Small.const 200)
  apply ((((header.add advance).add prepareBill).add commitBill).add linear).mono
  intro s
  unfold WideReachedQueueCapCm.overhead WideAuxJobQueueCm.fee WideAuxJobInputCm.fee
    WideAuxSignedCm.price Suspend.roundFee Suspend.prepFee Suspend.commitPrice Query.fee
  rw [address_length]
  rw [show WideAuxJobInputCm.input s.ordinal s.p (WideAuxSourceCm.mount s.c.field s.occurrence)=callbackArg s from rfl]
  unfold size
  dsimp only [pairArg,callbackArg,context,field,label,after,descentArg,descentReply,closeArg,reply,formatFee]
  omega

theorem uniform {W algCost : ℕ} : ∃ d : ℕ,∀ (s : Input) (B : ℕ),size s≤B →
    WideAuxJobQueueCm.fee s.addrW s.ordinal s.p (field s) (reply s)
      (WideRelaxedAuxSourceCm.price s.c W algCost s.occurrence s.ordinal s.p s.reply)+2 ≤
      RelaxedDescentCm.price s.c W algCost+(B+2)^d := by
  obtain ⟨d,existsBound⟩ := scale
  refine ⟨d,fun s B fits=>?_⟩
  unfold field reply
  rw [WideReachedQueueCapCm.additive]
  exact Nat.add_le_add_left ((existsBound s).trans (Nat.pow_le_pow_left (by omega) d)) _

end WideQueueAdminScaleCm

#print axioms WideQueueAdminScaleCm.uniform
