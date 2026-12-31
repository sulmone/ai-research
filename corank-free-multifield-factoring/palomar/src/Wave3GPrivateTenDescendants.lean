/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenReachedArray
import all Wave3GPrivateTenMask
import all Wave3GPrivateTenCovered

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenDescendants

open Filter Finset FifthIncoming
open Wave3GPrivateTenBoxes (Bin boxes cutoffs)
open Wave3GPrivateTenMask (Mask usable represented)
open Wave3GPrivateTenCentered (primes)
open Wave3GPrivateTenPaidCapture (Callback)
open Wave3GPrivateTenPaidScan (order launchable)
open Wave3GPrivateTenBalanced (chosen)
open Wave3GPrivateTenReachedErasure (band)
open MainPrivateScreenReports (State factor_support)
open MainPrivateStoppedDriver (DescentReply)
open MainInternalChildLoop (Outcome)
open MainRoutedRational (lowEdge)
open KalaiClassLaw
open scoped Classical BigOperators Topology

open private interval from Wave3GPrivateTenMask
open private mem_octave from Wave3GPrivateTenCovered

set_option maxHeartbeats 4400000
set_option maxRecDepth 16000

def slot (N p : ℕ) : Fin 10 :=
  (order.find? (fun j=>decide (p∈primes N j))).getD 0

private theorem find_slot {N p : ℕ} (l : List (Fin 10))
    (h : ∃ i∈l,p∈primes N i) :
    p∈primes N ((l.find? (fun j=>decide (p∈primes N j))).getD 0) := by
  induction l with
  | nil =>
    obtain ⟨_,m,_⟩:=h
    exact (List.not_mem_nil m).elim
  | cons j rest ih =>
    by_cases test : p∈primes N j
    · simp [test]
    · obtain ⟨i,si,si'⟩ := h
      have isin : i∈rest := (List.mem_cons.mp si).resolve_left (fun e=>test (e ▸ si'))
      simpa [List.find?_cons,test] using ih ⟨i,isin,si'⟩

private theorem slot_correct {N p : ℕ}
    (sep : ∀ j k : Fin 10,j≠k → Disjoint (primes N j) (primes N k))
    (i : Fin 10) (known : p∈primes N i) : slot N p=i := by
  have whereI : i∈order := List.mem_finRange i
  have found := find_slot order ⟨i,whereI,known⟩
  by_cases neq : slot N p=i
  · exact neq
  · exact (Finset.disjoint_left.mp (sep _ _ neq) found known).elim

/-- Every prime in the verified factor list is assigned its own
centered, surviving source tag. The assignment uses the actual
ten-screen order. -/
theorem factor_tag :
    ∀ᶠ N : ℕ in atTop,∀ (mask : Mask N) (z : Reduced N),z∈represented mask →
      ∀ (q : ℕ),q.Prime → q∣z.a →
        ∃ i : Bin N,i.1=slot N q ∧ q∈band i ∧ ¬mask i q ∧ ¬NumericalPrimeBands.bad q := by
  filter_upwards [cutoffs,Wave3GPrivateTenCentered.actual_ten_windows] with N ⟨_,range,_⟩ ⟨_,sep,_⟩
  intro mask z hz q qp d
  obtain ⟨x,prod⟩:=(mem_filter.mp hz).2
  rw [prod] at d
  obtain ⟨p,hp,div⟩:=(qp.prime.dvd_finsetProd_iff id).mp d
  obtain ⟨i,_,h⟩:=mem_biUnion.mp hp
  have u : p∈Wave3GPrivateTenMask.usable mask i := (mem_powersetCard.mp (x.2 i).property).1 h
  have pp := (sourcePrimeData (mem_filter.mp u).1).1
  have eq : q=p := ((Nat.dvd_prime pp).mp div).resolve_left qp.ne_one
  subst p
  have s0 : 0 < i.2.val := (by decide : 0<4).trans_le (range i).1
  have w : q∈primes N i.1 := mem_biUnion.mpr ⟨i.2.val,i.2.property,mem_octave s0 u⟩
  exact ⟨i,(slot_correct sep i.1 w).symm,(mem_filter.mp u).1,(mem_filter.mp u).2.2.1,(mem_filter.mp u).2.2.2⟩

abbrev ChildBook (T : ℕ→Type) := PrivateFactorSearchLoop.Coins T

def search {N : ℕ} {W : Type} {T : ℕ→Type}
    (localSearch : (i : Fin 10)→(p : ℕ)→T p→Outcome N W) (p : ℕ) (g : T p) : Outcome N W :=
  localSearch (slot N p) p g

def reply {N : ℕ} {W : Type} :
    Outcome N (List ((ℕ×ℕ)×W))→DescentReply N (List ((ℕ×ℕ)×W))
  | .failed => .discarded
  | .row w => .completed w
  | .factor d proper => .factor ⟨d,proper⟩

def callback {N : ℕ} {W : Type} {T : ℕ→Type}
    (k : (i : Fin 10)→(p : ℕ)→T p→Outcome N W)
    (book : List (Reduced N)→(z : Reduced N)→(s : State z.a)→launchable N s→ChildBook T s.factors) :
    Callback N (List ((ℕ×ℕ)×W)) :=
  fun history z s cert => reply (PrivateFactorSearchLoop.run T (search k) s.factors (book history z s cert))

theorem callback_records {N : ℕ} {W : Type} {T : ℕ→Type}
    (k : (i : Fin 10)→(p : ℕ)→T p→Outcome N W)
    (book : List (Reduced N)→(z : Reduced N)→(s : State z.a)→launchable N s→ChildBook T s.factors)
    (history : List (Reduced N)) (z : Reduced N) (s : State z.a) (cert : launchable N s)
    {rows : List ((ℕ×ℕ)×W)} (seen : callback k book history z s cert=.completed rows) :
    rows.map Prod.fst=s.factors := by
  unfold callback at seen
  cases h : PrivateFactorSearchLoop.run T (search k) s.factors (book history z s cert) with
  | failed => simp only [h,reply] at seen; cases seen
  | factor d proper => simp only [h,reply] at seen; cases seen
  | row w =>
    simp only [h,reply,DescentReply.completed.injEq] at seen
    subst rows
    exact PrivateFactorSearchLoop.recorded T (search k) s.factors _ _ h

/-- The global callback prices the exact ordered product of local
descendant searches. The premise is the price at one surviving tag on
the same resident field. -/
theorem callback_price :
    ∀ᶠ N : ℕ in atTop,∀ (mask : Mask N) (z : Reduced N),z∈represented mask →
      ∀ (s : State z.a),launchable N s → ∀ {W : Type} {T : ℕ→Type} [∀ p,Fintype (T p)]
      (r : (i : Fin 10)→(p : ℕ)→T p→Outcome N W) (scale : ℕ),
      (∀ (i : Bin N) (p : ℕ),p∈band i→¬mask i p→¬NumericalPrimeBands.bad p→
        scale*((univ : Finset (T p)).filter (fun g=>(r i.1 p g).failedFlag=true)).card ≤
          Fintype.card (T p)) →
      scale*((univ : Finset (ChildBook T s.factors)).filter
        (fun g=>(PrivateFactorSearchLoop.run T (search r) s.factors g).failedFlag=true)).card
        ≤N.size*Fintype.card (ChildBook T s.factors) := by
  filter_upwards [factor_tag,eventually_ge_atTop (4:ℕ)] with N tag large
  intro mask z hz s ready W T carrier r scale bill
  have step (pe : ℕ×ℕ) (hp : pe∈s.factors) :
      scale*((univ : Finset (T pe.1)).filter (fun g=>(search r pe.1 g).failedFlag=true)).card≤
      Fintype.card (T pe.1) := by
    have p := (s.valid pe hp).1
    have e : pe.1∣z.a := by
      rw [←ready.1]
      exact (factor_support s.factors s.valid p).mp (List.mem_map_of_mem (f:=Prod.fst) hp)
    obtain ⟨i,eq,banded,good,num⟩ := tag mask z hz pe.1 p e
    simpa only [search,←eq] using bill i pe.1 banded good num
  have h := PrivateFactorSearchLoop.debit T (search r) scale s.factors step
  have fs : s.factors.length≤z.a.size := by
    have m := PrivateFactorSearchLoop.lengthPrice s.factors s.valid
    rw [ready.1] at m
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (m.trans_lt (Nat.lt_size_self _))).le
  have fit : z.a≤N := by
    have sq : z.a^2≤4*N := z.leading_square_bound
    by_contra! bad
    nlinarith only [sq,Nat.mul_le_mul large (Nat.le_refl N),Nat.mul_self_lt_mul_self bad]
  exact h.trans (Nat.mul_le_mul_right _ (fs.trans (Nat.size_le_size fit)))

end Wave3GPrivateTenDescendants

#print axioms Wave3GPrivateTenDescendants.factor_tag
#print axioms Wave3GPrivateTenDescendants.callback_records
#print axioms Wave3GPrivateTenDescendants.callback_price
