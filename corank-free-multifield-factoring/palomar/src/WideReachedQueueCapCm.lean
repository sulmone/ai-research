/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQueueExecCm
public import Batteries.Tactic.OpenPrivate
import all WideAuxSourceCm
public import WideAuxSignedCm
import all WideAuxJobQueueCm
import all WideAuxSignedCm

@[expose] public section

/-! Charge the actual retimed callbacks by a fixed finite cap from
their reached readers. Keep the bounded descent charge additive. -/
noncomputable section
namespace WideReachedQueueCapCm

open BitTape BitXCode BitTape.Packing
open FairStoppedSuffix FairStoppedSuffix.Reader
open RelaxedTerminalReaderCm (rootReader root_eq)
open RelaxedDispatchCm (Mount)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open private prepare from WideAuxSourceCm
open WideAuxSignedCm (close)

set_option maxRecDepth 24500
set_option maxHeartbeats 5800000

variable {N : ℕ}

def maximum {α : Type} (pay : α→ℕ) : Reader α→ℕ
  | .done a => pay a
  | .draw l r => max (maximum pay l) (maximum pay r)

theorem read_le {α : Type} (pay : α→ℕ) (r : Reader α) {a : α} {xs tail : List Bool}
    (ran : r.read xs=some (a,tail)) : pay a≤ maximum pay r := by
  induction r generalizing xs with
  | done b =>
    have h : b=a := congrArg Prod.fst (Option.some.inj ran)
    simp only [maximum,h,le_rfl]
  | draw l r hl hr =>
    cases xs with
    | nil => simp [Reader.read] at ran
    | cons b xs =>
      cases b
      · exact (hl ran).trans (le_max_left _ _)
      · exact (hr ran).trans (le_max_right _ _)

def overhead (c : Mount N) (addrW occurrence i p : ℕ) (o : Outcome N Word) :=
  WideAuxJobQueueCm.fee addrW i p (WideAuxSourceCm.mount c.field occurrence)
    (WideAuxSignedCm.output occurrence i p o) (WideAuxSignedCm.price c.field occurrence i p o 0)+2

theorem additive (c : Mount N) (addrW W algCost occurrence i p : ℕ) (o : Outcome N Word) :
    WideAuxJobQueueCm.fee addrW i p (WideAuxSourceCm.mount c.field occurrence)
      (WideAuxSignedCm.output occurrence i p o) (WideRelaxedAuxSourceCm.price c W algCost occurrence i p o)+2 =
    RelaxedDescentCm.price c W algCost+overhead c addrW occurrence i p o := by
  unfold overhead WideAuxJobQueueCm.fee WideRelaxedAuxSourceCm.price WideAuxSignedCm.price Suspend.roundFee
  omega

def administrative (c : Mount N) (addrW occurrence : ℕ) : ℕ→List ℕ→ℕ
  | i, p::ps => maximum (overhead c addrW occurrence i p) (rootReader c p)+
      administrative c addrW occurrence (i+1) ps
  | _, [] => 0

theorem trace_cap {c : Mount N} {addrW W algCost occurrence i ps replies fair coins work}
    (actual : WideRetimedMainQueueCm.Trace c addrW W algCost occurrence i ps replies fair coins work) :
    work≤ps.length*RelaxedDescentCm.price c W algCost+administrative c addrW occurrence i ps := by
  induction actual with
  | done => simp [administrative]
  | @next j p rest rs fair used tail unread paid o fits someHit cover chronology ih =>
    have decode : (rootReader c p).read (used++unread)=some (o,unread) := by
      simpa only [←root_eq] using someHit
    have head := read_le (overhead c addrW occurrence j p) (rootReader c p) decode
    rw [additive,List.length_cons,Nat.succ_mul,administrative]
    omega

theorem book {W addrW : ℕ} {c : Mount N} (ready : c.Ready W) (algCost occurrence i : ℕ)
    (reports : ∀ R,c.field.Active R → RelaxedDescentCm.reportUnit c W*
      LateInternalGatePrices.genus R.child≤algCost)
    (ps : List ℕ) (fits : ∀p∈ps,p.size≤W) (fair : Stream) (b : WideReachedQueueBookCm.Book c ps)
    (covered : Draw.Covers fair 0 (MainInternalFreshTape.toList _ b)) :
    ∃ used left work, MainInternalFreshTape.toList _ b=used++left ∧
      (WideReachedQueueBookCm.outcome c ps b).length=ps.length ∧
      work≤ps.length*RelaxedDescentCm.price c W algCost+administrative c addrW occurrence i ps ∧
      WideAuxJobQueueCm.Trace WideRelaxedAuxSourceCm.block addrW (WideAuxSourceCm.mount c.field occurrence)
        i ps (WideReachedQueueExecCm.replies occurrence i ps (WideReachedQueueBookCm.outcome c ps b))
        fair used work := by
  obtain ⟨left,read⟩ := WideReachedQueueBookCm.book_read c ps b
  obtain ⟨used,work,eq,raw⟩ := WideReachedQueueExecCm.trace (addrW:=addrW) ready algCost occurrence reports ps fits i fair covered read
  exact ⟨used,left,work,eq,WideReachedQueueExecCm.read_length c ps read,trace_cap raw,
    WideRetimedMainQueueCm.physical ready algCost occurrence reports raw⟩

end WideReachedQueueCapCm

#print axioms WideReachedQueueCapCm.additive
#print axioms WideReachedQueueCapCm.trace_cap
#print axioms WideReachedQueueCapCm.book
