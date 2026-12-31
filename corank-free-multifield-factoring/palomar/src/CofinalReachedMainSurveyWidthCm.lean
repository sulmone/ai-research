/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainSurveyWidthCm

@[expose] public section

/-! Apply the actual factor scan's width receipt to each numbered
Main reply. The common survey envelope depends on the served field
width, two stock bounds and the final private ordinal. -/

noncomputable section
namespace CofinalReachedMainSurveyWidthCm

open BitTape BitXCode BitTape.Packing BitTape.Private
open BitTape.Private.Entry (Served)
open TreeIO (width)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial primes)
open CappedPrivateDescendantSlotCm (Row result)
open CappedPrivateDescendantDemandCm (Record frame)
open CappedPrivateDescendantWalkCm (Trace)
open CofinalMainSurveyWidthCm
open BandLowerDependenciesCm (bounds)
open BitYBackend (Rate Cost)
open Filter

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 7300000

theorem returned {N W Q r : ℕ} {P : Draw.Block Pair.Port} {ctx : T} {src : Trial N}
    (serve : Served P ctx N W src) (row : Row N) (fits : row.original.endpoint.a≤N)
    {coins tail : List Bool} {o : Outcome N Records}
    (hit : primes src row.factors coins=some (o,tail)) :
    width (FactorScan.tree (result Q r row o))≤FactorScan.bound N W := by
  have norm : SmallPart.value row.factors≤N := row.norm.symm ▸ fits
  obtain ⟨_,_,cap,_⟩ := FactorScan.exec serve row.legal norm hit
  cases o with
  | failed=>exact cap
  | factor d proper=>exact cap
  | row rs=>
    by_cases good : CappedPrivateDescendantSlotCm.accepted Q r row rs=true
    · simpa only [result,ite_eq_left good] using cap
    · rw [result,ite_eq_right good]
      change 3≤FactorScan.bound N W
      unfold FactorScan.bound
      omega

theorem trace {N W Q r C lo hi i : ℕ} {P : Draw.Block Pair.Port} {field ctx : T} {src : Trial N}
    {rows : List (Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (serve : Served P ctx N W src)
    (actual : Trace field ctx lo hi Q r C W src i rows receipts coins tail work) :
    ∃ tagged : List (Record N),receipts=tagged.map (frame lo hi) ∧
      tagged.map Prod.fst=List.range' i rows.length ∧
      ∀ t∈tagged,width (FactorScan.tree t.2)≤FactorScan.bound N W ∧ t.1 < i + rows.length := by
  induction actual with
  | done=>exact ⟨[],rfl,rfl,by simp⟩
  | @next i row rest receipts coins middle tail o later fits reached next ih=>
    obtain ⟨tags,read,indexed,widths⟩ := ih
    refine ⟨(i,result Q r row o)::tags,?_,?_,?_⟩
    · simp only [List.map_cons,←read]
      rfl
    · simp only [List.map_cons,indexed,List.length_cons,List.range'_succ]
    · intro t ht
      rcases List.mem_cons.mp ht with same|old
      · subst t
        exact ⟨returned serve row fits reached,by simp only [List.length_cons]; omega⟩
      · exact ⟨(widths t old).1,by have bound := (widths t old).2; simp only [List.length_cons]; omega⟩

def envelope (N W endOrdinal lo hi : ℕ) :=
  let raw := FactorScan.bound N W
  (4*(lo.size+hi.size)+3) + endOrdinal.size + (2*raw+4*endOrdinal.size+3) +
    raw + (raw*traffic lo hi+80)

theorem fits {N W endOrdinal lo hi firstLo firstHi : ℕ} (records : List (Record N))
    (order : ∀ t∈records,t.1 < endOrdinal)
    (count : records.length≤endOrdinal)
    (physical : ∀ t∈records,width (FactorScan.tree t.2)≤FactorScan.bound N W) :
    let M := envelope N W endOrdinal lo hi
    width (bounds lo hi)≤M ∧ records.length.size≤M ∧
    ∀ row∈records,width (HistoryDemandSurveyCm.mainFrame firstLo firstHi row)≤M ∧
      Survey.wr (HistoryDemandSurveyCm.mainKeys lo hi row)≤M ∧ HistoryDemandSurveyCm.mainFee lo hi row≤M := by
  intro M
  have ctx := context_width lo hi
  have slots := Nat.size_le_size count
  refine ⟨by dsimp [M,envelope]; omega,by dsimp [M,envelope]; omega,?_⟩
  intro row h
  have raw := physical row h
  have ordinal := Nat.size_le_size (order row h).le
  have printed := frame_width row firstLo firstHi
  have tags := keys_width row lo hi
  have bill := (main_fee row lo hi).trans (Nat.add_le_add_right (Nat.mul_le_mul_right (traffic lo hi) raw) 80)
  dsimp [M,envelope]
  exact ⟨by omega,by omega,by omega⟩

theorem rate {X : ℕ→Type} {w j lo hi : Cost X} {jRate loRate hiRate : ℝ}
    (field : Rate 0 w) (ordinal : Rate jRate j) (lower : Rate loRate lo) (upper : Rate hiRate hi) :
    Rate 0 (fun N x=>envelope N (w N x) (j N x) (lo N x) (hi N x)) := by
  have raw := FactorScan.bound_rate field
  have limits := lower.size.add upper.size
  have clock := ((Rate.c 38).left limits).add (Rate.c 335)
  have context := ((Rate.c 4).left limits).add (Rate.c 3)
  have row := (((Rate.c 2).left raw).add ((Rate.c 4).left ordinal.size)).add (Rate.c 3)
  have bill := (raw.left clock).add (Rate.c 80)
  exact (((context.add ordinal.size).add row).add raw).add bill

end CofinalReachedMainSurveyWidthCm

#print axioms CofinalReachedMainSurveyWidthCm.trace
#print axioms CofinalReachedMainSurveyWidthCm.fits
#print axioms CofinalReachedMainSurveyWidthCm.rate
