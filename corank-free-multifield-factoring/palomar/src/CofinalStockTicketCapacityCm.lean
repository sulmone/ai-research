/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainStockReceiptCm
public import CofinalRadixCapacityCm
public import WideReachedQueueArchiveCm
public import BitYBackendRate
import all BitYBackendRate

@[expose] public section

/-! Bound the actual Main survey keys, wide certificates, and ticket
population at the original input size. The row width remains the
measured serialized width used by the radix initializer. -/
noncomputable section
namespace CofinalStockTicketCapacityCm

open BitTape BitXCode BitTape.Packing
open BitYBackend (Rate Cost)
open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rationalCutoff timeTop)
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainKeys)
open PrivateRadixQueriesCm (keys primeKey)
open WideReachedQueueArchiveCm (Item items certificates)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 33500
set_option maxHeartbeats 7700000

theorem exp_lt_input (a : ℝ) (C : ℕ) (positive : 0<C) :
    ∀ᶠ N : ℕ in atTop,(C:ℝ)*exp (a*H N)≤(N:ℝ) := by
  let c := log (C:ℝ)
  have Cpos : (0:ℝ)<C := Nat.cast_pos.mpr positive
  have c0 : 0≤c := log_nonneg (Nat.one_le_cast.mpr positive)
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp Dtop
  filter_upwards [geometry,grows.eventually_ge_atTop (a+c),timeTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with N g big large Npos
  have dp := zero_lt_one.trans_le g.1
  have lp := zero_lt_one.trans_le g.2.1
  have identity : (D N)^(2/3:ℝ)*H N=log (N:ℝ) := by
    unfold H
    rw [←mul_assoc,←rpow_add dp]
    norm_num
    exact div_mul_cancel₀ _ lp.ne'
  have cost := mul_le_mul_of_nonneg_right big (zero_le_one.trans large)
  have cost' : (a+c)*H N ≤ (D N)^(2/3:ℝ)*H N := by
    simpa only [Function.comp_apply] using cost
  rw [identity] at cost'
  have carried := le_mul_of_one_le_right c0 large
  calc
    _ = exp (c+a*H N) := by rw [exp_add,show exp c=(C:ℝ) from exp_log Cpos]
    _ ≤ exp (log (N:ℝ)) := exp_le_exp.mpr (by nlinarith only [cost',carried])
    _ = _ := exp_log (Nat.cast_pos.mpr Npos)

theorem stock_key_capacity : ∀ᶠ N : ℕ in atTop,2*rationalCutoff N+1≤N := by
  have stockRate := (AuxiliaryPrintedScales.alphabetScale (83/100) 1024 (by norm_num) (by norm_num)).eventually
    (Iio_mem_nhds (by norm_num : (1024:ℝ)<1025))
  filter_upwards [stockRate,timeTop.eventually_gt_atTop 0,exp_lt_input 1025 3 (by decide)] with N level hp reserve
  have logBound := (div_lt_iff₀ hp).mp level
  rw [←CofinalMainStockReceiptCm.stock_alphabet] at logBound
  have pos : (0:ℝ)<rationalCutoff N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have good : (rationalCutoff N:ℝ)≤exp ((1025:ℝ)*H N) := by
    rw [←exp_log pos]
    exact exp_le_exp.mpr logBound.le
  have bound := (mul_le_mul_of_nonneg_left good (by norm_num : (0:ℝ)≤3)).trans reserve
  have nat : 3*rationalCutoff N≤N := by exact_mod_cast bound
  have one : 1≤rationalCutoff N := Nat.one_le_pow _ _ (by decide)
  omega

theorem main_key_upper {N lower upper p : ℕ} {r : Record N} (leaf : p∈mainKeys lower upper r) : p≤upper := by
  cases r with
  | mk i outcome=>
    cases outcome with
    | failed=>cases leaf
    | factor d proper=>cases leaf
    | row groups=>
      obtain ⟨grp,_,inside⟩ := List.mem_flatMap.mp leaf
      obtain ⟨a,_,hit⟩ := List.mem_flatMap.mp inside
      exact ((BandLowerDependenciesCm.prime_mem lower upper p a.rational).mp hit).2.1

theorem wide_prime_upper {N i field lo hi : ℕ} (main : List (Record N)) (outs : List (MainInternalChildLoop.Outcome N MainInternalRequestLoop.Word))
    {x : Item N} (present : x∈items field i (WideMainDemandCm.primes lo hi main) outs) : x.prime≤hi := by
  have source : ∀ {ps : List ℕ} {result : List (MainInternalChildLoop.Outcome N MainInternalRequestLoop.Word)} {j : ℕ},
      x∈items field j ps result → x.prime∈ps := by
    intro ps
    induction ps with
    | nil=>intro result j hit; cases hit
    | cons p ps ih=>
      intro result j hit
      cases result with
      | nil=>cases hit
      | cons o os=>
        change x∈⟨field,j,p,o⟩::items field (j+1) ps os at hit
        rcases List.mem_cons.mp hit with same|later
        · subst x
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih later)
  obtain ⟨row,atList,mem⟩ := (BandDemandTargetMountCm.key_mem _ _).mp (source present)
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp atList
  exact main_key_upper mem

theorem wide_certificate_upper {N i field lo hi : ℕ} (main : List (Record N))
    (outs : List (MainInternalChildLoop.Outcome N MainInternalRequestLoop.Word)) {cert : PrivateCompletionMaskCm.Certificate}
    (present : cert∈certificates (items field i (WideMainDemandCm.primes lo hi main) outs)) : cert.1≤hi := by
  obtain ⟨x,mem,eq⟩ := List.mem_filterMap.mp present
  have upper := wide_prime_upper main outs mem
  cases hit : x.reply with
  | failed=>simp [Item.cert,hit] at eq
  | factor d proper=>simp [Item.cert,hit] at eq
  | row word=>
    have h : (x.prime,x.raw)=cert := Option.some.inj (by simpa only [Item.cert,hit] using eq)
    exact h ▸ upper

theorem ticket_envelope (rs : List (List ℕ)) (M : ℕ)
    (room : ∀ r∈rs,Survey.wr r≤M) : (keys rs 0).length≤rs.length*(M+1) := by
  rw [CofinalRadixCapacityCm.ticket_count]
  have sumBound (ss : List (List ℕ)) (span : ∀ r∈ss,r.length≤M) :
      (ss.map List.length).sum+ss.length ≤ ss.length*(M+1) := by
    induction ss with
    | nil=>simp
    | cons r rs ih=>
      have head := span r List.mem_cons_self
      have tail := ih (fun r h=>span r (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  exact sumBound rs (fun r h=>((list_width num r).1).trans (room r h))

/-- An actual family of Main request lists inherits the capacity of
its capped row population and local serialized survey envelope. -/
theorem population_capacity {X : ℕ→Type} {a b : ℝ} {M : Cost X}
    (rs : ∀ N,X N→List (List ℕ))
    (count : Rate a (fun N x=>(rs N x).length)) (widthRate : Rate b M)
    (room : ∀ᶠ N : ℕ in atTop,∀ x,∀ r∈rs N x,Survey.wr r≤M N x) :
    ∀ᶠ N : ℕ in atTop,∀ x,2*(rs N x).length≤N ∧ (keys (rs N x) 0).length≤N := by
  have plus := widthRate.add ((Rate.c 1).widen widthRate.sign)
  have product := count.mul plus
  filter_upwards [room,product.bound 1 (by norm_num),exp_lt_input (a+b+1) 2 (by decide)] with N fits paid cap
  intro x
  have nat : 2*((rs N x).length*(M N x+1))≤N := by
    have pay := (mul_le_mul_of_nonneg_left (paid x) (by norm_num : (0:ℝ)≤2)).trans cap
    exact_mod_cast pay
  have subset := ticket_envelope (rs N x) (M N x) (fits x)
  have twice : 2*(rs N x).length≤2*((rs N x).length*(M N x+1)) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  exact ⟨twice.trans nat,subset.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans nat)⟩

end CofinalStockTicketCapacityCm

#print axioms CofinalStockTicketCapacityCm.stock_key_capacity
#print axioms CofinalStockTicketCapacityCm.wide_certificate_upper
#print axioms CofinalStockTicketCapacityCm.population_capacity
