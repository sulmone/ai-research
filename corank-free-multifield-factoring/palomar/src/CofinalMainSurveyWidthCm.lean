/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryDemandSurveyCm
public import BitTapePackDemandVisit
public import Batteries.Tactic.OpenPrivate
import all BitTapePackDemandVisit
import all BandLowerDependenciesCm
import all PrivateDescendantTagsCm

@[expose] public section

/-! Bound the actual stock requests and their computation by the
original reached Main row and the binary width of the two bounds. -/

noncomputable section
namespace CofinalMainSurveyWidthCm

open BitTape BitXCode BitTape.Packing BitTape.Private
open TreeIO (width)
open Genus (width_num)
open BitYPrivate (listTree)
open BitYBackend (Rate Cost)
open Filter
open CappedPrivateDescendantDemandCm (Record)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open PrivateWordProduct (Records)
open PrivateDescendantTagsCm (wordKeys recordKeys wordFee recordFee)
open BandLowerDependenciesCm (primes bounds)
open private rowFee from BandLowerDependenciesCm

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6800000

private theorem factor_keys (lo hi : ℕ) (fs : SmallPart.Factors) :
    Survey.wr (primes lo hi fs)≤width (Log.factorsTree fs) := by
  induction fs with
  | nil=>exact le_rfl
  | cons pe tail ih=>
    rcases pe with ⟨p,e⟩
    change Survey.wr (if BandLowerDependenciesCm.within lo hi p then p::primes lo hi tail else primes lo hi tail)≤
      width (.pair (Log.pointTree (p,e)) (Log.factorsTree tail))
    rw [TreeIO.pair_width]
    have point : width (num p)≤width (Log.pointTree (p,e)) := by
      change width (num p)≤width (.pair (num p) (num e))
      rw [TreeIO.pair_width]
      omega
    split
    · rw [show Survey.wr (p::primes lo hi tail)=width (.pair (num p) (listTree num (primes lo hi tail))) from rfl,
        TreeIO.pair_width]
      change width (listTree num (primes lo hi tail))≤width (Log.factorsTree tail) at ih
      omega
    · omega

private theorem word_keys (lo hi : ℕ) (word : Word) :
    Survey.wr (wordKeys lo hi word)≤width (Log.wordTree word) := by
  induction word with
  | nil=>exact le_rfl
  | cons a tail ih=>
    change Survey.wr (primes lo hi a.rational++wordKeys lo hi tail)≤
      width (.pair (Log.atomTree a) (Log.wordTree tail))
    have cap := (Demand.wr_append _ _).trans (add_le_add (factor_keys lo hi a.rational) ih)
    unfold Log.atomTree
    simp only [TreeIO.pair_width]
    omega

private theorem record_keys (lo hi : ℕ) (rs : Records) :
    Survey.wr (recordKeys lo hi rs)≤width (Log.recordsTree rs) := by
  induction rs with
  | nil=>exact le_rfl
  | cons r rest ih=>
    change Survey.wr (wordKeys lo hi r.2++recordKeys lo hi rest)≤
      width (.pair (Log.recordTree r) (Log.recordsTree rest))
    have cap := (Demand.wr_append _ _).trans (add_le_add (word_keys lo hi r.2) ih)
    change _≤width (.pair (.pair (Log.pointTree r.1) (Log.wordTree r.2)) (Log.recordsTree rest))
    simp only [TreeIO.pair_width]
    omega

private theorem word_fee (lo hi : ℕ) (word : Word) :
    wordFee lo hi word≤width (Log.wordTree word)*(rowFee lo hi+90) := by
  induction word with
  | nil=>
    change 8≤1*(rowFee lo hi+90)
    omega
  | cons a rest ih=>
    let A := width (Log.atomTree a)
    let K := rowFee lo hi
    have factors : width (Log.factorsTree a.rational)≤A := by
      simp only [A,Log.atomTree,TreeIO.pair_width]
      omega
    have original := ((list_width Log.pointTree a.rational).1).trans factors
    have selected := ((list_width num (primes lo hi a.rational)).1).trans ((factor_keys lo hi a.rational).trans factors)
    have paid := Nat.mul_le_mul_right K original
    have head : a.rational.length*K+22*(primes lo hi a.rational).length+60≤(A+1)*(K+90) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
      omega
    change a.rational.length*K+22*(primes lo hi a.rational).length+60+wordFee lo hi rest≤
      width (.pair (Log.atomTree a) (Log.wordTree rest))*(K+90)
    rw [TreeIO.pair_width]
    change _≤(A+width (Log.wordTree rest)+1)*(K+90)
    rw [show A+width (Log.wordTree rest)+1=(A+1)+width (Log.wordTree rest) by omega,Nat.add_mul]
    exact add_le_add head ih

private theorem record_fee (lo hi : ℕ) (rs : Records) :
    recordFee lo hi rs≤width (Log.recordsTree rs)*(rowFee lo hi+165) := by
  induction rs with
  | nil=>
    change 8≤1*(rowFee lo hi+165)
    omega
  | cons r rest ih=>
    let K := rowFee lo hi
    let A := width (Log.wordTree r.2)
    have sel := ((list_width num (wordKeys lo hi r.2)).1).trans (word_keys lo hi r.2)
    have fee := word_fee lo hi r.2
    change (wordKeys lo hi r.2).length≤A at sel
    change wordFee lo hi r.2≤A*(K+90) at fee
    have head : wordFee lo hi r.2+22*(wordKeys lo hi r.2).length+50≤(A+1)*(K+165) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
      rw [Nat.mul_add] at fee
      omega
    have area : A+1≤width (Log.recordTree r)+1 := by
      change A+1≤width (.pair (Log.pointTree r.1) (Log.wordTree r.2))+1
      rw [TreeIO.pair_width]
      change A+1≤width (Log.pointTree r.1)+A+1+1
      omega
    have first := head.trans (Nat.mul_le_mul_right (K+165) area)
    change wordFee lo hi r.2+22*(wordKeys lo hi r.2).length+50+recordFee lo hi rest≤
      width (.pair (Log.recordTree r) (Log.recordsTree rest))*(K+165)
    rw [TreeIO.pair_width,
      show width (Log.recordTree r)+width (Log.recordsTree rest)+1=
        (width (Log.recordTree r)+1)+width (Log.recordsTree rest) by omega,Nat.add_mul]
    exact add_le_add first ih

def traffic (lo hi : ℕ) := 38*(lo.size+hi.size)+335

theorem context_width (lo hi : ℕ) : width (bounds lo hi)≤4*(lo.size+hi.size)+3 := by
  have a := width_num lo
  have b := width_num hi
  rw [bounds,TreeIO.pair_width]
  omega

theorem keys_width {N : ℕ} (r : Record N) (lo hi : ℕ) :
    Survey.wr (HistoryDemandSurveyCm.mainKeys lo hi r)≤width (FactorScan.tree r.2) := by
  rcases r with ⟨i,o⟩
  cases o with
  | failed=>
    change width (.nil : T)≤width (.pair (.tag 0) .nil)
    decide
  | factor d proper=>
    change width (.nil : T)≤width (.pair (.tag 2) (num d))
    rw [TreeIO.pair_width,TreeIO.nil_width]
    omega
  | row rs=>
    exact (record_keys lo hi rs).trans (Source.width_right (FactorScan.tree (.row rs : Outcome N Records)))

theorem frame_width {N : ℕ} (r : Record N) (firstLo firstHi : ℕ) :
    width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r)≤2*width (FactorScan.tree r.2)+4*r.1.size+3 := by
  have projected := keys_width r firstLo firstHi
  have index := width_num r.1
  change width (.pair (.pair (num r.1) (FactorScan.tree r.2))
    (listTree num (HistoryDemandSurveyCm.mainKeys firstLo firstHi r)))≤_
  simp only [TreeIO.pair_width]
  change width (listTree num (HistoryDemandSurveyCm.mainKeys firstLo firstHi r))≤_ at projected
  omega

theorem main_fee {N : ℕ} (r : Record N) (lo hi : ℕ) :
    HistoryDemandSurveyCm.mainFee lo hi r≤width (FactorScan.tree r.2)*traffic lo hi+80 := by
  rcases r with ⟨i,o⟩
  cases o with
  | failed=>
    change 80≤_+80
    omega
  | factor d proper=>
    change 80≤_+80
    omega
  | row rs=>
    have raw := Source.width_right (FactorScan.tree (.row rs : Outcome N Records))
    change width (Log.recordsTree rs)≤width (FactorScan.tree (.row rs : Outcome N Records)) at raw
    have exactTraffic : traffic lo hi=rowFee lo hi+165 := by
      unfold traffic rowFee
      omega
    have cost := (record_fee lo hi rs).trans (Nat.mul_le_mul_right (rowFee lo hi+165) raw)
    rw [←exactTraffic] at cost
    change recordFee lo hi rs+65+15≤width (FactorScan.tree (.row rs : Outcome N Records))*traffic lo hi+80
    omega

end CofinalMainSurveyWidthCm

#print axioms CofinalMainSurveyWidthCm.keys_width
#print axioms CofinalMainSurveyWidthCm.frame_width
#print axioms CofinalMainSurveyWidthCm.main_fee
