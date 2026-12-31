/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMatchedFenceCm
public import BulkMatchedPayloadCm
public import BitTapeRationalBranch
public import ExpandedRadixRecoveryCm
import all BitTapeRationalBranch

public section

/-! Consume the successful replies before one source fence. The first
body stays on its own tape; later matching rows are drained. -/
noncomputable section
namespace BulkMatchedSelectCm

open BitTape
open ExpandedRadixRecoveryCm (injection)

set_option maxRecDepth 33000
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 90000

abbrev Tape := Merge.Stack ⊕ Bool

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (fence replies flag chosen scratch : List Cell) : Store Tape Cell :=
  Sum.elim (Merge.setup fence replies flag) (fun b=>if b then chosen else scratch)

@[expose] def fenceAt : Tape := .inl .edges
@[expose] def repliesAt : Tape := .inl .values
@[expose] def hitAt : Tape := .inl .result
@[expose] def chosenAt : Tape := .inr true
@[expose] def scratchAt : Tape := .inr false

private def compareLink := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def payloadPort : BulkMatchedPayloadCm.Tape→Tape
  | .source=>repliesAt
  | .scratch=>scratchAt
  | .output=>chosenAt
private def payloadLink := injection payloadPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

def compare := compareLink.subcall BulkMatchedFenceCm.block
private def harvest (keep : Bool) := payloadLink.subcall (BulkMatchedPayloadCm.block keep)
private def hasBody (v : View Tape Cell) := (v chosenAt).isSome
private def visit := Rational.Branch.choose hasBody (harvest false) (harvest true)
private def clear := Block.clear hitAt
private def lap := (visit.seq clear).seq compare
def block := compare.seq (lap.loop hitAt)

@[expose] def selected (prior : List Cell) (hits : List Row) : List Cell :=
  if prior=[] then (hits.head?.map fun r=>bits r.2).getD [] else prior

@[expose] def indicator (hits : List Row) : List Cell := if hits=[] then [] else [.mark]
@[expose] def charge (w b n : ℕ) := n*(5*w+2*b+30)+1
@[expose] def fee (w b n : ℕ) := 3*w+8+1+charge w b n

private theorem compared (w limit : ℕ) (a : List Bool) (suffix prior : List Cell)
    (hits rest : List Row) (fEnd : limit<2^w)
    (fit : ∀ r ∈ hits++rest,r.1<2^w)
    (inside : ∀ r ∈ hits,r.1<limit) (outside : ∀ r ∈ rest,limit≤r.1) :
    compare.Exec (bank (BitTape.ready w (limit,a)++suffix) (BitTape.output w (hits++rest)) [] prior [])
      (bank (BitTape.ready w (limit,a)++suffix) (BitTape.output w (hits++rest)) (indicator hits) prior [])
      (3*w+8) := by
  let fence := BitTape.ready w (limit,a)++suffix
  have mounted {bits flag : List Cell} {cost : ℕ}
      (h : BulkMatchedFenceCm.block.Exec (Merge.setup fence bits []) (Merge.setup fence bits flag) cost) :
      compare.Exec (bank fence bits [] prior []) (bank fence bits flag prior []) cost := by
    exact compareLink.subrun h (fun _=>rfl) (fun _=>rfl)
      (by
        rintro (i|p) g
        · rw [compareLink.forward i (.inl i) rfl] at g
          cases g
        · cases p <;> rfl)
  cases hits with
  | nil =>
    cases rest with
    | nil => exact (mounted (BulkMatchedFenceCm.noReply fence)).mono (by omega)
    | cons r rs =>
      have found := BulkMatchedFenceCm.compare fEnd (fit r List.mem_cons_self) a r.2 suffix (BitTape.output w rs)
      have out : BulkMatchedFenceCm.flag limit r.1=[] := by
        simp [BulkMatchedFenceCm.flag,Nat.not_lt_of_ge (outside r List.mem_cons_self)]
      rw [out] at found
      exact mounted found
  | cons r rs =>
    have found := BulkMatchedFenceCm.compare fEnd (fit r List.mem_cons_self) a r.2 suffix (BitTape.output w (rs++rest))
    have hit : BulkMatchedFenceCm.flag limit r.1=[.mark] := by
      simp [BulkMatchedFenceCm.flag,inside r List.mem_cons_self]
    rw [hit] at found
    exact mounted found

private theorem visited (w : ℕ) (r : Row) (rest fence prior : List Cell) :
    visit.Exec (bank fence (BitTape.ready w r++rest) [.mark] prior [])
      (bank fence rest [.mark] (selected prior [r]) [])
      (BulkMatchedPayloadCm.fee (prior.isEmpty) w r.2+2) := by
  have mounted (keep : Bool) :
      (harvest keep).Exec (bank fence (BitTape.ready w r++rest) [.mark] prior [])
        (bank fence rest [.mark] ((if keep then bits r.2 else [])++prior) [])
        (BulkMatchedPayloadCm.fee keep w r.2) := by
    have ran := BulkMatchedPayloadCm.reached keep w r.1 r.2 rest prior
    exact payloadLink.subrun ran (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (i|b) h
      · cases i <;> first | rfl | (
          change payloadLink.fromSlot repliesAt=none at h
          rw [payloadLink.forward .source repliesAt rfl] at h
          cases h)
      · cases b
        · change payloadLink.fromSlot scratchAt=none at h
          rw [payloadLink.forward .scratch scratchAt rfl] at h
          cases h
        · change payloadLink.fromSlot chosenAt=none at h
          rw [payloadLink.forward .output chosenAt rfl] at h
          cases h)
  cases prior with
  | nil =>
    have no : hasBody (peek (bank fence (BitTape.ready w r++rest) [.mark] [] []))=false := rfl
    simpa [visit,selected] using Rational.Branch.choose_no (P:=harvest false) no (mounted true)
  | cons p tail =>
    have yes : hasBody (peek (bank fence (BitTape.ready w r++rest) [.mark] (p::tail) []))=true := rfl
    simpa [visit,selected] using Rational.Branch.choose_yes (D:=harvest true) yes (mounted false)

private theorem go (w b limit : ℕ) (a : List Bool) (suffix prior : List Cell) (hits rest : List Row)
    (fEnd : limit<2^w) (fit : ∀ r ∈ hits++rest, r.1<2^w ∧ r.2.length≤b)
    (inside : ∀ r ∈ hits, r.1<limit ∧ r.2≠[]) (outside : ∀ r ∈ rest,limit≤r.1) :
    (lap.loop hitAt).Exec
      (bank (BitTape.ready w (limit,a)++suffix) (BitTape.output w (hits++rest)) (indicator hits) prior [])
      (bank (BitTape.ready w (limit,a)++suffix) (BitTape.output w rest) [] (selected prior hits) [])
      (charge w b hits.length) := by
  induction hits generalizing prior with
  | nil =>
    have same : selected prior []=prior := by
      unfold selected
      split_ifs with h
      · subst prior
        rfl
      · rfl
    simp only [indicator, charge, List.nil_append,List.length_nil,zero_mul,zero_add,same]
    exact Block.exit lap (i:=hitAt) rfl
  | cons r tail ih =>
    let fence := BitTape.ready w (limit,a)++suffix
    let after := BitTape.output w (tail++rest)
    let picked := selected prior [r]
    have a' := visited w r after fence prior
    have clean := Block.clear_exec hitAt
      (m:=bank fence after [.mark] picked []) (s:=bank fence after [] picked [])
      (a:=[.mark]) rfl rfl (by
        rintro (i|p) h
        · cases i <;> first | rfl | exact (h rfl).elim
        · cases p <;> rfl)
    have fitTail (v) (h : v ∈ tail++rest) := fit v (List.mem_cons_of_mem _ h)
    have next := compared w limit a suffix picked tail rest fEnd (fun _ h => (fitTail _ h).1)
      (fun _ h => (inside _ (List.mem_cons_of_mem _ h)).1) outside
    have openHit : (bank fence (BitTape.output w ((r::tail)++rest)) (indicator (r::tail)) prior []) hitAt≠[] :=
      by simp [indicator,bank,hitAt,Merge.setup,Merge.bank]
    have turn : lap.Exec (bank fence (BitTape.output w ((r::tail)++rest)) (indicator (r::tail)) prior [])
        (bank fence after (indicator tail) picked []) (BulkMatchedPayloadCm.fee prior.isEmpty w r.2+2+1+3+1+(3*w+8)) :=
      (a'.seq clean).seq next
    have later := ih picked fitTail (fun _ h=>inside _ (List.mem_cons_of_mem _ h))
    have unchanged : selected picked tail=selected prior (r::tail) := by
      have nonempty := (inside r List.mem_cons_self).2
      cases prior <;> simp [picked,selected,bits,nonempty]
    rw [unchanged] at later
    have length := (fit r List.mem_cons_self).2
    exact (turn.iter openHit later).mono (by
      unfold charge BulkMatchedPayloadCm.fee
      cases prior <;> simp [List.length_cons,Nat.add_mul] <;> omega)

theorem reached (w b limit : ℕ) (a : List Bool) (suffix prior : List Cell) (hits rest : List Row)
    (fEnd : limit<2^w) (fit : ∀ r ∈ hits++rest,r.1<2^w ∧ r.2.length≤b)
    (inside : ∀ r ∈ hits, r.1<limit ∧ r.2≠[]) (outside : ∀ r ∈ rest,limit≤r.1) :
    block.Exec (bank (BitTape.ready w (limit,a)++suffix) (BitTape.output w (hits++rest)) [] prior [])
      (bank (BitTape.ready w (limit,a)++suffix) (BitTape.output w rest) [] (selected prior hits) [])
      (fee w b hits.length) :=
  (compared w limit a suffix prior hits rest fEnd (fun r h=>(fit r h).1)
    (fun r h=>(inside r h).1) outside).seq (go w b limit a suffix prior hits rest fEnd fit inside outside)

end BulkMatchedSelectCm

#print axioms BulkMatchedSelectCm.reached
