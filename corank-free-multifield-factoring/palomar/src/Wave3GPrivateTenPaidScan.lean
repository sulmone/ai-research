/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenPaidReport
import all MainPrivateScreenReports

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenPaidScan

open Filter Finset
open scoped Classical Topology
open Wave3GPrivateTenPaidReport (Coins Safe advance)
open Wave3GPrivateTenCentered (primes)
open Wave3GPrivateTenCenteredPrefix (quotaForms window)
open Wave3GPrivateTenCenteredVisit (capVisits)
open Wave3GPrivateTenBoxes (cutoffs)
open Wave3GPrivateTenMask (Mask represented)
open Wave3GPrivateTenCutoffs (target bits)
open Wave3GPrivateTenEntropy (count)
open MainPrivateScreenReports (State factor_support)
open KalaiClassLaw

open private smallPrime from MainPrivateScreenReports

set_option maxHeartbeats 3200000
set_option maxRecDepth 14000

abbrev Counts := Fin 10 → ℕ

def order : List (Fin 10) := List.finRange 10

def Tape (N : ℕ) (B : ℚ) : List (Fin 10) → Type
  | [] => PUnit
  | j::tail => Coins N B j × Tape N B tail

instance tapeFintype (N : ℕ) (B : ℚ) : ∀ l,Fintype (Tape N B l)
  | [] => inferInstanceAs (Fintype PUnit)
  | j::rest =>
    letI := tapeFintype N B rest
    inferInstanceAs (Fintype (Coins N B j × Tape N B rest))

def passes {a : ℕ} (N : ℕ) (j : Fin 10) (s : State a) : Prop :=
  count N j ≤ (s.primes ∩ primes N j).card

def launchable {a : ℕ} (N : ℕ) (s : State a) : Prop :=
  SmallPart.value s.factors=a ∧ ∀ p∈s.primes,∃ j : Fin 10,p∈primes N j

inductive ScanResult (N a : ℕ)
  | discarded (used : Counts)
  | exhausted (j : Fin 10)
  | launch (used : Counts) (state : State a) (verified : launchable N state)

def scan {N a : ℕ} {B : ℚ} (caps : Counts) :
    (l : List (Fin 10)) → Counts → State a → Tape N B l → ScanResult N a
  | [], used, state, _ =>
    if good : launchable N state then .launch used state good else .discarded used
  | j::rest, used, state, t =>
    if used j<caps j then
      let next := advance state t.1
      let past := Function.update used j (used j+1)
      if passes N j next then scan caps rest past next t.2 else .discarded past
    else .exhausted j

def along {N a : ℕ} {B : ℚ} : (l : List (Fin 10)) → State a → Tape N B l → State a
  | [], state, _ => state
  | _::rest, state, t => along rest (advance state t.1) t.2

def safeAlong {N a : ℕ} {B : ℚ} : (l : List (Fin 10)) → State a → Tape N B l → Prop
  | [], _, _ => True
  | _::rest, state, t => Safe state.remaining_pos t.1 ∧ safeAlong rest (advance state t.1) t.2

private theorem find_small {a p y : ℕ} (s : State a)
    (hp : p.Prime) (div : p∣a) (cap : p≤y) (rough : SmallPart.Rough y s.remaining) :
    p∈s.primes := by
  change p∈(s.factors.map Prod.fst).toFinset
  rw [List.mem_toFinset,factor_support _ s.valid hp]
  have d := hp.dvd_mul.mp (s.product.symm ▸ div)
  exact d.resolve_right (rough p (smallPrime hp) cap)

private theorem cutoff_mono (N : ℕ) {i j : Fin 10} (le : i≤j) :
    target N i≤target N j := by
  unfold target bits
  apply Nat.pow_le_pow_right (by decide)
  have p : (i.val+1)^2≤(j.val+1)^2 := Nat.pow_le_pow_left (Nat.succ_le_succ le) 2
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ p))

theorem represented_passes {N : ℕ} {z : Reduced N}
    (cut : ∀ i : Wave3GPrivateTenBoxes.Bin N,i.2.val≤bits N i.1)
    (quota : ∀ J,z∈quotaForms N J) {B : ℚ} (j : Fin 10) (s : State z.a)
    (g : Coins N B j) (ok : Safe s.remaining_pos g) : passes N j (advance s g) := by
  have q := (mem_filter.mp (quota ({j} : Finset (Fin 10)))).2 j (mem_singleton_self j)
  apply q.trans (card_le_card _)
  intro p hp
  obtain ⟨tag,div⟩ := mem_filter.mp hp
  obtain ⟨t,ht,pt⟩ := mem_biUnion.mp tag
  have bounds := (mem_filter.mp pt).1
  have pr := (mem_filter.mp pt).2
  have up : p≤target N j := (mem_Ioc.mp bounds).2.trans
    (Nat.pow_le_pow_right (by decide) (cut ⟨j,t,ht⟩))
  exact mem_inter.mpr ⟨find_small _ pr div up (Wave3GPrivateTenPaidReport.rough s g ok),tag⟩

theorem represented_launch {N a : ℕ}
    (support : ∀ p : ℕ,p.Prime → p∣a → ∃ j : Fin 10,p∈primes N j ∧ p≤target N j)
    (s : State a) (complete : SmallPart.Rough (target N (Fin.last 9)) s.remaining) :
    launchable N s := by
  have remainDvd := PrivateScreenTape.remainingDivides s
  have one : s.remaining=1 := by
    by_contra h
    let p := s.remaining.minFac
    have pr : p.Prime := Nat.minFac_prime h
    have dp : p∣s.remaining := Nat.minFac_dvd _
    obtain ⟨j,_,bound⟩ := support p pr (dp.trans remainDvd)
    exact complete p (smallPrime pr) (bound.trans (cutoff_mono N (Fin.le_last j))) dp
  refine ⟨?_,?_⟩
  · simpa only [one,mul_one] using s.product
  · intro p hp
    obtain ⟨pr,dv⟩ := s.prime_dvd hp
    obtain ⟨j,tag,_⟩ := support p pr dv
    exact ⟨j,tag⟩

private theorem final_rough {N a : ℕ} {B : ℚ} (l : List (Fin 10)) (s : State a)
    (g : Tape N B l) (ok : safeAlong l s g) (last : l.getLast?=some (Fin.last 9)) :
    SmallPart.Rough (target N (Fin.last 9)) (along l s g).remaining := by
  induction l generalizing s with
  | nil => simp at last
  | cons j rest ih =>
    cases rest with
    | nil =>
      have e : j=Fin.last 9 := Option.some.inj last
      subst j
      exact Wave3GPrivateTenPaidReport.rough s g.1 ok.1
    | cons k ks =>
      apply ih (advance s g.1) g.2 ok.2
      simpa only [List.getLast?_cons_cons] using last

theorem scan_launch {N : ℕ} {z : Reduced N} {B : ℚ}
    (cut : ∀ i : Wave3GPrivateTenBoxes.Bin N,i.2.val≤bits N i.1)
    (quota : ∀ J,z∈quotaForms N J)
    (support : ∀ p : ℕ,p.Prime → p∣z.a → ∃ j : Fin 10,p∈primes N j ∧ p≤target N j)
    (caps : Counts) (used : Counts) (s : State z.a) (g : Tape N B order)
    (room : ∀ j,used j<caps j) (ok : safeAlong order s g) :
    ∃ done : Counts,∃ result : State z.a,∃ verified : launchable N result,
      scan caps order used s g = .launch done result verified := by
  have last : order.getLast?=some (Fin.last 9) := by decide
  have ready := represented_launch support _ (final_rough order s g ok last)
  have distinct : order.Nodup := by decide
  have go (l : List (Fin 10)) (d : l.Nodup) (used : Counts) (st : State z.a)
      (t : Tape N B l) (good : safeAlong l st t) (sp : ∀ j∈l,used j<caps j)
      (endOk : launchable N (along l st t)) :
      ∃ done : Counts,scan caps l used st t=.launch done (along l st t) endOk := by
    induction l generalizing used st with
    | nil =>
      change launchable N st at endOk
      exact ⟨used,by simp only [scan,along,dite_eq_left endOk]⟩
    | cons j tail ih =>
      have dh := List.nodup_cons.mp d
      have h := sp j (List.mem_cons_self ..)
      let next := advance st t.1
      let past := Function.update used j (used j+1)
      have q := represented_passes cut quota j st t.1 good.1
      have rooms (k : Fin 10) (hk : k∈tail) : past k<caps k := by
        have ne : k≠j := fun eq => dh.1 (eq ▸ hk)
        simpa only [past,Function.update_of_ne ne] using sp k (List.mem_cons_of_mem j hk)
      obtain ⟨done,e⟩ := ih dh.2 past next t.2 good.2 rooms endOk
      exact ⟨done,by simpa only [scan,along,ite_eq_left h,ite_eq_left q,past,next] using e⟩
  obtain ⟨done,e⟩ := go order distinct used s g ok (fun j _ => room j) ready
  exact ⟨done,along order s g,ready,e⟩

/-- A represented norm follows every reached residual screen and exits
with a checked complete factor list when the fresh reports are safe. -/
theorem represented_scan :
    ∀ᶠ N : ℕ in atTop, ∀ (mask : Mask N) (z : Reduced N),z∈represented mask →
      ∀ {B : ℚ} (caps used : Counts) (s : State z.a) (g : Tape N B order),
      (∀ j,used j<caps j) → safeAlong order s g →
      ∃ done : Counts,∃ result : State z.a,∃ verified : launchable N result,
        scan caps order used s g = .launch done result verified := by
  filter_upwards [cutoffs,Wave3GPrivateTenCovered.covered_norm] with N ⟨_,bound,_⟩ cover
  intro mask z hz B caps used s g room safe
  obtain ⟨q,h⟩ := cover mask z hz
  exact scan_launch (fun i => (bound i).2) q h caps used s g room safe

end Wave3GPrivateTenPaidScan

#print axioms Wave3GPrivateTenPaidScan.represented_scan
