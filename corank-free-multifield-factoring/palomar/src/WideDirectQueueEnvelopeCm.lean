/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideSignedFormatterWidthCm
public import WideSignedFormatterFeeCm
public import WideDirectDescentCm

@[expose] public section

/-! Derive the queue overhead from the descent's checked raw output
area and binary field, prime and ordinal widths. -/
noncomputable section
namespace WideDirectQueueEnvelopeCm

open BitTape BitXCode
open TreeIO (width)
open BitTape.Genus (width_num)
open RelaxedDispatchCm (Mount)
open RelaxedTerminalReaderCm (rootReader root_eq)
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open BitTape.Private

set_option maxRecDepth 20000
set_option maxHeartbeats 3900000

variable {N : ℕ}

def scale (A B : ℕ) := A+60*B+40+WideSignedFormatterWidthCm.outputBound B+WideSignedFormatterFeeCm.bound B

theorem reached_size {W : ℕ} {c : Mount N} (ready : WideDirectCoefficientCm.Ready c W) (algCost addrW field i p B : ℕ)
    (reports : ∀ R,c.field.Active R → WideDirectDescentCm.reportUnit c W*LateInternalGatePrices.genus R.child≤algCost)
    (fits : p.size≤W) (Wfits : W≤B) (pos : 2≤B) (f : field.size≤B) (idx : i.size≤B) (next : (i+1).size≤B)
    (area : WideDirectDescentCm.area c W (WideDirectDescentCm.depth c)≤B)
    {bits tail : List Bool} {result : Outcome N Word} (reached : c.top p bits=some (result,tail)) :
    WideQueueAdminScaleCm.size ⟨N,c,addrW,field,i,p,result⟩≤ scale addrW B := by
  obtain ⟨used,eq,raw,ran⟩ := WideDirectDescentCm.run ready algCost reports p fits reached
  have rp := raw.trans area
  have root : width (c.field.root p)≤B :=
    (Public.Field.root_width ready.sized fits).trans ((Public.span_budget W).trans (by unfold WideDirectDescentCm.area at area; omega))
  have fieldData := Public.Field.data_width ready.sized (List.suffix_refl (c.field.S.first::c.field.S.tail))
  have spans := Public.span_budget W
  have resident : width (c.field.data (c.field.S.first::c.field.S.tail))≤B := by
    unfold Public.Field.span at spans
    unfold WideDirectDescentCm.area at area
    omega
  have prime := fits.trans Wfits
  have signed := WideSignedFormatterWidthCm.output B field i p pos f idx prime result rp
  have paid := WideSignedFormatterFeeCm.paid B field p (by omega) f prime result rp
  have fw := width_num field
  have iw := width_num i
  have jw := width_num (i+1)
  have pw := width_num p
  unfold WideQueueAdminScaleCm.size scale WideQueueAdminScaleCm.context WideQueueAdminScaleCm.after
    WideQueueAdminScaleCm.label WideQueueAdminScaleCm.callbackArg WideQueueAdminScaleCm.descentArg
    WideQueueAdminScaleCm.descentReply WideQueueAdminScaleCm.reply WideQueueAdminScaleCm.formatFee
    WideQueueAdminScaleCm.field WideAuxJobInputCm.context WideAuxSourceCm.input WideAuxSourceCm.mount
    RelaxedTerminalQueueCm.label
  simp only [TreeIO.pair_width,TreeIO.nil_width]
  omega

theorem maximum_le_of_reads {α : Type} (pay : α→ℕ) (r : Reader α) (B : ℕ)
    (valid : ∀ a xs tail,r.read xs=some (a,tail) → pay a≤B) :
    WideReachedQueueCapCm.maximum pay r≤B := by
  induction r with
  | done a => exact valid a [] [] rfl
  | draw l r hl hr =>
    exact max_le (hl (fun a xs tail run=>valid a (false::xs) tail run))
      (hr (fun a xs tail run=>valid a (true::xs) tail run))

theorem uniform : ∃ d : ℕ,∀ {N W : ℕ} {c : Mount N} (_ready : WideDirectCoefficientCm.Ready c W) (algCost addrW field i p B : ℕ)
    (_reports : ∀ R,c.field.Active R → WideDirectDescentCm.reportUnit c W*LateInternalGatePrices.genus R.child≤algCost)
    (_fits : p.size≤W) (_Wfits : W≤B) (_positive : 2≤B) (_fieldFits : field.size≤B)
    (_idx : i.size≤B) (_next : (i+1).size≤B) (_area : WideDirectDescentCm.area c W (WideDirectDescentCm.depth c)≤B),
    WideReachedQueueCapCm.maximum (WideReachedQueueCapCm.overhead c addrW field i p) (rootReader c p)
      ≤(scale addrW B+2)^d := by
  obtain ⟨d,deg⟩ := WideQueueAdminScaleCm.scale
  refine ⟨d,?_⟩
  intro N W c ready algCost addrW field i p B reports fits Wfits positive fieldFits idx next area
  apply maximum_le_of_reads
  intro o coins suffix read
  have reached : c.top p coins=some (o,suffix) := by simpa only [root_eq] using read
  let s : WideQueueAdminScaleCm.Input := ⟨N,c,addrW,field,i,p,o⟩
  have size := reached_size ready algCost addrW field i p B reports fits Wfits positive fieldFits idx next area reached
  exact (deg s).trans (Nat.pow_le_pow_left (Nat.add_le_add_right size 2) d)

end WideDirectQueueEnvelopeCm

#print axioms WideDirectQueueEnvelopeCm.reached_size
#print axioms WideDirectQueueEnvelopeCm.uniform
