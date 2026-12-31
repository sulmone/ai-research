/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridNumberedFactorProofCm
public import AuxiliaryPrintedScales
public import Batteries.Tactic.OpenPrivate
import all AuxiliaryPrintedScales
import all RelaxedAnchorWitnessCm
import all MainFloorReturnedParityCm

@[expose] public section

/-! Every rational prime in the reached Main receipts is below the
stock Main cutoff, including the retimed ordinary floor. -/
noncomputable section
namespace CofinalMainStockReceiptCm

open BitTape.Private.Entry (Setting)
open MainInternalChildLoop (Outcome orderedEntry)
open MainInternalRequestLoop (Word Atom)
open PrivateWordProduct (Records)
open RetimedMainCallbackCm (Plan routes)
open MainHybridReaderCm (descend branch source withChild)
open RetimedMainFloorOrdinaryCm (request completed completed_eq restored reader_eq)
open BitTape.Trial.Auxiliary (task)
open BitYSource.Rank (Request)
open FifthIncoming (fieldPrimes offsets)
open FifthSourceIncidence (pointSlope)
open SmallFactorStreamedTrials (read_map)
open RelaxedAnchorWitnessCm (TracedWitness trial_trace)
open CappedPrivateDescendantDemandCm (Record frame)
open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rationalCutoff timeTop)
open private bounded_row from RelaxedAnchorWitnessCm
open private noChildren from MainFloorReturnedParityCm
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 32800
set_option maxHeartbeats 7700000

variable {N k q : ℕ}

def Stock (Y : ℕ) (a : Atom) : Prop := ∀ pe∈a.rational,pe.1≤Y

def StockRecord (Y : ℕ) (item : Outcome N Records) : Prop :=
  ∀ rs,item=.row rs → ∀ rec∈rs,∀ a∈rec.2,Stock Y a

theorem stock_alphabet (N : ℕ) : rationalCutoff N=AuxiliaryPrintedScales.alphabet (83/100) 1024 N := by rfl

theorem floor_stock : ∀ᶠ N : ℕ in atTop,RetimedMainFloorOverrideCm.rational N≤rationalCutoff N := by
  have lower := (AuxiliaryPrintedScales.alphabetScale RetimedMainFloorOverrideCm.delta 1000
    (by norm_num [RetimedMainFloorOverrideCm.delta,TenScreenSchedule.delta_10]) (by norm_num)).eventually
      (Iio_mem_nhds (by norm_num : (1000:ℝ)<1012))
  have upper := (AuxiliaryPrintedScales.alphabetScale (83/100) 1024 (by norm_num) (by norm_num)).eventually
    (Ioi_mem_nhds (by norm_num : (1012:ℝ)<1024))
  filter_upwards [lower,upper,timeTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with N low high Hpos positive
  rw [RetimedMainFloorOverrideCm.rational_eq positive,stock_alphabet]
  have logs := (div_lt_div_iff_of_pos_right Hpos).mp (low.trans high)
  have floorPos : (0:ℝ)<(AuxiliaryPrintedScales.alphabet RetimedMainFloorOverrideCm.delta 1000 N:ℕ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have stockPos : (0:ℝ)<(AuxiliaryPrintedScales.alphabet (83/100) 1024 N:ℕ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  exact Nat.cast_le.mp ((log_lt_log_iff floorPos stockPos).mp logs).le

theorem frame_bound (r : Request N) (marked : Bool) (Y : ℕ) (cut : r.params.y≤Y)
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {raw alg candidates : ℕ} {w tail : List Bool} {word : Word}
    (hit : BitYSource.Frame.run (r.trial rh grh marked) raw alg candidates w=some (.row word,tail))
    (child : ∀ p (s : ZMod p) (w t : List Bool) (L : Word),p.Prime → r.params.base<p →
      r.params.child p s w=some (.row L,t) → ∀ a∈L,Stock Y a) : ∀ a∈word,Stock Y a := by
  obtain ⟨_,v,rat,algebraic,children,rank,rawChecks,ratOk,algOk,shape,trace⟩ :=
    MainReachedFrameTraceCm.frame r marked raw alg candidates hit
  intro a ha
  rw [shape] at ha
  rcases List.mem_cons.mp ha with eq|old
  · subst a
    exact fun pe h=>(ratOk.2.1 pe h).2.1.trans cut
  · have all : ∀ a∈children.flatten,Stock Y a := by
      apply AuxiliaryReturnedTrace.everyJoined _ trace
      intro p seen word reached atom h
      obtain ⟨bits,left,found⟩ := reached
      obtain ⟨above,_,e,mem⟩ := orderedEntry seen
      exact child p (pointSlope p v) bits left word (algOk.2.1 (p,e) mem).1 above found atom h
    exact all a old

theorem floor_bound (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) (prime : q.Prime)
    (hq : a.s.Q∈fieldPrimes (request c a s h j).s.M) (hr : a.s.r∈offsets (request c a s h j).s.M)
    (box : 16≤(request c a s h j).s.M*(request c a s h j).s.V) (cut : RetimedMainFloorOverrideCm.rational N≤rationalCutoff N)
    {coins tail : List Bool} {word : Word}
    (hit : (completed c a s h j).read coins=some (.row word,tail)) : ∀ a∈word,Stock (rationalCutoff N) a := by
  let r := request c a s h j
  rw [completed_eq,restored,read_map,reader_eq c a s h j prime.pos hq hr box] at hit
  have trace : TracedWitness r (.internal q s) word := bounded_row (fun u e=>trial_trace u e) _ _ _ hit
  obtain ⟨i,rat,alg,children,got,raw,ratOk,algOk,shape,child⟩ := trace
  obtain ⟨_,empty⟩ := noChildren (fun _=>rfl) child
  subst children
  change word=[⟨q,(task r true i).v,rat,(q,1)::alg⟩] at shape
  subst word
  intro z hz
  rw [List.mem_singleton] at hz
  subst z
  exact fun pe mem=>(ratOk.2.1 pe mem).2.1.trans cut

theorem internal (c : Plan N) (a : Setting k N) (geometry : MainHybridParityCm.Geometry a)
    (cut : RetimedMainFloorOverrideCm.rational N≤rationalCutoff N) :
    ∀ h j q (s : ZMod q),q.Prime → ∀ coins tail word,
      descend c a h j q s coins=some (.row word,tail) → ∀ z∈word,Stock (rationalCutoff N) z := by
  intro h
  induction h with
  | zero =>
    intro j q s entered coins tail word hit
    rw [descend] at hit
    cases hit
  | succ h ih =>
    intro j q s entered coins tail word hit
    rw [MainHybridReaderCm.descend_step] at hit
    by_cases range : q≤2^(c.level (j+1)).bits
    · rw [ite_eq_left range] at hit
      by_cases carry : q≤2^(c.level (j+1)).frame.cut
      · rw [ite_eq_left carry] at hit
        exact ih _ q s entered coins tail word hit
      · rw [ite_eq_right carry] at hit
        by_cases terminal : (c.cut (j+1)).next=c.schedule.terminal
        · rw [ite_eq_left terminal] at hit
          have box : 16≤(request c a s h (j+1)).s.M*(request c a s h (j+1)).s.V :=
            geometry.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
          exact floor_bound c a s h (j+1) entered geometry.Q geometry.r box cut hit
        · rw [ite_eq_right terminal] at hit
          let r := withChild (c.later a q s h (j+1)) (branch c a true h (j+1))
          apply frame_bound r true (rationalCutoff N) le_rfl hit
          intro p t bits suffix word prime above reach
          change branch c a true h (j+1) p t bits=some (.row word,suffix) at reach
          change 2^c.schedule.terminal<p at above
          rw [branch,ite_eq_right (not_le_of_gt above)] at reach
          split at reach
          · exact ih (j+1) p t prime bits suffix word reach
          · cases reach
    · rw [ite_eq_right range] at hit
      cases hit

theorem source_bound (c : Plan N) (a : Setting k N) (geometry : MainHybridParityCm.Geometry a)
    (cut : RetimedMainFloorOverrideCm.rational N≤rationalCutoff N) {p : ℕ} {coins tail : List Bool} {word : Word}
    (hit : source c a p coins=some (.row word,tail)) : ∀ z∈word,Stock (rationalCutoff N) z := by
  let r := withChild (c.first a p) (branch c a false N.size.size (routes (c.tag p)))
  apply frame_bound r false (rationalCutoff N) le_rfl hit
  intro q s bits suffix word prime above reach
  change branch c a false N.size.size (routes (c.tag p)) q s bits=some (.row word,suffix) at reach
  change 2^c.schedule.terminal<q at above
  rw [branch,ite_eq_right (not_le_of_gt above)] at reach
  split at reach
  · exact internal c a geometry cut _ _ q s prime bits suffix word reach
  · cases reach

theorem scanned (c : Plan N) (a : Setting k N) (geometry : MainHybridParityCm.Geometry a)
    (cut : RetimedMainFloorOverrideCm.rational N≤rationalCutoff N) (fs : SmallPart.Factors)
    {coins tail : List Bool} {item : Outcome N Records}
    (hit : BitDirectPrivateSlots.primes (source c a) fs coins=some (item,tail)) : StockRecord (rationalCutoff N) item := by
  induction fs generalizing coins tail item with
  | nil=>
    rw [BitDirectPrivateSlots.primes] at hit
    cases hit
    intro rs eq
    cases eq
    simp
  | cons pe rest ih=>
    rw [BitDirectPrivateSlots.primes] at hit
    rcases hitSingle : source c a pe.1 coins with _|⟨value,left⟩
    · rw [hitSingle] at hit
      cases hit
    rw [hitSingle,Option.bind_some] at hit
    cases value with
    | failed =>
      cases hit
      intro rs eq
      cases eq
    | factor p proper =>
      cases hit
      intro rs eq
      cases eq
    | row word =>
      obtain ⟨⟨o,next⟩,reach,eq⟩ := Option.map_eq_some_iff.mp hit
      change (PrivateFactorSearchLoop.consReturned pe word o,next)=(item,tail) at eq
      cases eq
      cases o with
      | failed =>
        intro rs eq
        cases eq
      | factor p proper =>
        intro rs eq
        cases eq
      | row lower =>
        intro rs eq
        change Outcome.row ((pe,word)::lower)=Outcome.row rs at eq
        cases eq
        intro rec mem atom appears
        rcases List.mem_cons.mp mem with row|row
        · subst rec
          exact source_bound c a geometry cut hitSingle atom appears
        · exact (ih reach lower rfl) rec row atom appears

private theorem validated {N Q r : ℕ} (row : CappedPrivateDescendantSlotCm.Row N) {item : Outcome N Records}
    (cert : StockRecord (rationalCutoff N) item) :
    StockRecord (rationalCutoff N) (CappedPrivateDescendantSlotCm.result Q r row item) := by
  intro rs eq
  cases item with
  | failed=>cases eq
  | factor p proper=>cases eq
  | row returned=>
    change (if CappedPrivateDescendantSlotCm.accepted Q r row returned then Outcome.row returned else .failed)=Outcome.row rs at eq
    by_cases h : CappedPrivateDescendantSlotCm.accepted Q r row returned=true
    · rw [ite_eq_left h] at eq
      cases eq
      exact cert _ rfl
    · rw [ite_eq_right h] at eq
      cases eq

theorem recorded (c : Plan N) (a : Setting k N) (geometry : MainHybridParityCm.Geometry a)
    (cut : RetimedMainFloorOverrideCm.rational N≤rationalCutoff N)
    {field ctx : BitXCode.T} {lo hi Q r C W i : ℕ}
    {rows : List (CappedPrivateDescendantSlotCm.Row N)} {receipts : List BitXCode.T} {coins tail : List Bool} {work : ℕ}
    (trace : CappedPrivateDescendantWalkCm.Trace field ctx lo hi Q r C W (source c a) i rows receipts coins tail work) :
    ∃ tagged : List (Record N),receipts=tagged.map (frame lo hi) ∧
      tagged.map Prod.fst=List.range' i rows.length ∧ ∀ t∈tagged,StockRecord (rationalCutoff N) t.2 := by
  induction trace with
  | done=>exact ⟨[],rfl,rfl,by simp⟩
  | @next i row rest receipts coins middle tail o later fits reached next ih=>
    obtain ⟨tags,printed,numbered,cert⟩ := ih
    refine ⟨(i,CappedPrivateDescendantSlotCm.result Q r row o)::tags,?_,?_,?_⟩
    · simp only [List.map_cons,←printed]
      rfl
    · simp only [List.map_cons,numbered,List.length_cons,List.range'_succ]
    · intro t ht
      rcases List.mem_cons.mp ht with same|old
      · subst t
        exact validated row (scanned c a geometry cut row.factors reached)
      · exact cert t old

end CofinalMainStockReceiptCm

#print axioms CofinalMainStockReceiptCm.floor_stock
#print axioms CofinalMainStockReceiptCm.recorded
