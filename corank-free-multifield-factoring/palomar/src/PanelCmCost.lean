module

public import PanelCm
public import BitTapePanelMean
import all BitTapePanelMean

@[expose] public section

/-! Reciprocal-probability charging for the single-bit admission gate.
Adapted from the MIT-licensed OneNorm Panel cost and chance proofs. -/
noncomputable section
namespace BitTape.PanelCm
open BitTape.Compact (Stack bin)
open BitTape.Panel (start win answer load valid prefix_eq count count_le index_lt index_eq
  digits indexOf guess guessCost guessed guessed_iff covers zeros found leafPrice token add)
open BitXHeap (Safe encode)
open BitYFeasible (Small)
open BitYParameters (Query)
open NativeLiteralPrimeTest (test)
open BitZFair (law readPrefix)
open MeasureTheory
open scoped ENNReal
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

variable {f : ℕ → ℕ → ℕ}

def reserve (P : EngineCm f) (N k : ℕ) :=
  Inspect.price N + leafPrice N + (2*Panel.digits N+3) + guessCost N.size + prepCost P N k +
    (P.clock.index k N).size + (f k N).size + N.size + 40 + P.scale N k

def gateBits (P : EngineCm f) (N k : ℕ) (w : Stream) :=
  readPrefix (width P N k) (Fair.drop (Panel.digits N) w)
def extra (P : EngineCm f) (N k : ℕ) (w : Stream) :=
  if Thin.wins (gateBits P N k w) then 2^width P N k else 0
def factor (P : EngineCm f) (N : ℕ) (w : Stream) := 1+∑ k ∈ Finset.range (count N), extra P N k w

theorem price_le (P : EngineCm f) (N : ℕ) (w : Stream) :
    price P N w ≤ reserve P N (indexOf N w)*factor P N w := by
  let k := indexOf N w
  have hv : extra P N k w ≤ ∑ j ∈ Finset.range (count N),extra P N j w :=
    Finset.single_le_sum (f:=fun j => extra P N j w) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (index_lt N w))
  have h : price P N w ≤ reserve P N k + P.scale N k*extra P N k w := by
    simp only [price,play,add,chosen,guess,attempt,run,reserve]
    change _ ≤ _ + P.scale N (indexOf N w) * extra P N (indexOf N w) w
    unfold extra gateBits
    dsimp only [k] at *
    split_ifs <;> (try dsimp only) <;> omega
  apply h.trans
  rw [factor,mul_add,mul_one]
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul (Nat.le_add_left _ _) hv

theorem reserve_small (P : EngineCm f) : Small BitYParameters.width (fun s => reserve P s.N s.k) := by
  have x := BitZClock.digits
  have c : Small BitYParameters.width (fun s => Inspect.price s.N) := by
    obtain ⟨d,h⟩ := Inspect.small
    exact ⟨d, fun s => (h s.N).trans (Nat.pow_le_pow_left (by unfold BitYParameters.width;omega) _)⟩
  have a := P.clock.indexSmall
  have b := P.clock.fuelSmall
  have g := ((Small.const 2).mul x).add (.const 3)
  have j := ((Small.const 3).mul x).add (.const 4)
  have v := ((x.mul g).add ((Small.const 3).mul x)).add (.const 4)
  have guess' := ((((j.add (.const 1)).add g).add (.const 1))).add
    ((v.add (.const 1)).add ((x.add (.const 2)).add (.const 2)))
  have leaf' := (((((Small.const (3+1)).add (x.bits.add (.const 2))).add (.const 1)).add
    (x.add (.const 2))).add (.const 1)).add (.const 1)
  have z : Small BitYParameters.width (fun s => s.N.size+s.k+2) := Small.scale.add (.const 2)
  have prep' := ((z.pow P.clock.degree).add (.const 1)).add
    (((Small.const 4).mul b).add (.const 2))
  have coin := ((Small.const 2).mul x.bits).add (.const 3)
  have base := ((((c.add leaf').add coin).add guess').add prep').add a
  exact (((base.add b).add x).add (.const 40)).add
    P.small

theorem reserve_poly (P : EngineCm f) : ∃ d : ℕ, ∀ N k : ℕ, 0<N → k<count N → reserve P N k≤(N.size+2)^d := by
  obtain ⟨d,h⟩ := reserve_small P
  refine ⟨2*d,fun N k pos lt => (h ⟨N,k,pos⟩).trans ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  change N.size+k+2≤(N.size+2)^2
  have e := count_le pos
  nlinarith

def degree (P : EngineCm f) := (reserve_poly P).choose
def base (P : EngineCm f) (N : ℕ) := (N.size+2)^(degree P)
def cap (P : EngineCm f) (N : ℕ) := base P N*(1+∑ k ∈ Finset.range (count N),2^width P N k)

theorem charge (P : EngineCm f) {N : ℕ} (pos : 0<N) (w : Stream) :
    price P N w ≤ base P N*factor P N w :=
  (price_le P N w).trans (Nat.mul_le_mul_right _ ((reserve_poly P).choose_spec N _ pos (index_lt N w)))

theorem capped (P : EngineCm f) {N : ℕ} (pos : 0<N) (w : Stream) : price P N w ≤ cap P N := by
  apply (charge P pos w).trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  unfold extra
  split <;> simp

theorem bound (P : EngineCm f) {N : ℕ} (pos : 0<N) :
    Restart.Bound (sample P) .flag .x (start N) (2*cap P N) (valid N) := by
  constructor
  · change bin N ≠ []
    intro h
    have e : 0<N.size := Nat.lt_size.mpr (by rw [pow_zero];omega)
    rw [←Compact.bin_len,h] at e
    contradiction
  · intro w
    obtain ⟨a,b⟩ := sample_exec P N pos w
    refine ⟨_,_,_,a,b,Nat.mul_le_mul_left _ (capped P pos w),?_⟩
    cases h : reply P N w with
    | none => rw [ite_eq_right (by intro e;cases e)];rfl
    | some u =>
      rw [ite_eq_left (by rfl)]
      exact ⟨rfl,u,rfl,by cases u <;> exact reply_safe pos h⟩

def probability (P : EngineCm f) (N : ℕ) :=
  Retry.success (Restart.trial (sample P) .flag) Status.accept
    (Restart.initial (sample P) (start N)) (2*cap P N+1)

theorem prob_eq (P : EngineCm f) {N : ℕ} (pos : 0<N) :
    probability P N = law.real {w | (reply P N w).isSome=true} := by
  unfold probability Retry.success
  congr 1
  ext w
  obtain ⟨a,b⟩ := sample_exec P N pos w
  simp only [Set.mem_ofPred_eq,Restart.attempt a b (Nat.mul_le_mul_left 2 (capped P pos w)) .flag]
  cases reply P N w <;> simp [answer,start,Panel.load,win,Compact.setup]

theorem prob_prime (P : EngineCm f) {N : ℕ} (pos : 0<N) (h : test N=true) :
    probability P N = 1 := by
  rw [prob_eq P pos]
  simp [reply,h,probReal_univ]

theorem prob_le (P : EngineCm f) (N : ℕ) : probability P N ≤ 1 := by
  unfold probability Retry.success
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem lower {P : EngineCm f} {N k : ℕ} {S : Set Stream}
    (pos : 0<N) (no : test N=false) (lt : k<count N) (m : MeasurableSet S)
    (h : ∀ w ∈ S, (chosen P N k w).out.isSome=true) :
    (1/2:ℝ)^Panel.digits N * law.real S ≤ probability P N := by
  rw [prob_eq P pos]
  have e := Fair.withTail_mass 0 (encode (Panel.digits N) k) m
  simp only [BitXHeap.encode_length] at e
  rw [←e]
  refine measureReal_mono ?_
  intro w hw
  have eq := index_eq lt hw.1
  have tail : Fair.drop (Panel.digits N) w ∈ S := by
    have a : Fair.drop (0+(encode (Panel.digits N) k).length) w ∈ S := hw.2
    simpa using a
  simp only [Set.mem_ofPred_eq,reply,no,Bool.false_eq_true,ite_false,play,add,eq,found,Option.isSome_map]
  exact h _ tail

theorem positive (P : EngineCm f) {N : ℕ} (one : 1<N) (correct : test N=true ↔ N.Prime) :
    0<probability P N := by
  have pos : 0<N := by omega
  cases e : test N
  case true => rw [prob_prime P pos e];exact zero_lt_one
  have np : ¬ N.Prime := by intro a;have := correct.mpr a;rw [e] at this;contradiction
  obtain ⟨d,dvd,gt,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt one).mp np
  have h : 0<count N := by unfold count;positivity
  have u := Fair.measurable_cylinder 0 (encode N.size d)
  refine lt_of_lt_of_le ?_ (lower (P:=P) pos e h u ?_)
  · rw [Fair.cylinder_mass]
    positivity
  · intro w hw
    have eq : readPrefix N.size w=encode N.size d := prefix_eq hw (by simp)
    have ok := (guessed_iff N (encode N.size d) (by simp)).mpr (by
      rw [BitXHeap.value_encode (lt.trans (Nat.lt_size_self _))]
      exact ⟨gt,lt,dvd⟩)
    simp [chosen,guess,guessed,eq,ok]

theorem selected (P : EngineCm f) {N k : ℕ} (pos : 0<N) (no : test N=false)
    (gt : 0<k) (lt : k<count N) :
    (1/2:ℝ)^Panel.digits N * ((1/2:ℝ)^width P N k *
      P.chance N k) ≤ probability P N := by
  let E := P.event N k
  let x := List.replicate (width P N k) false
  have m : MeasurableSet E := P.measurable pos k
  have e := Fair.withTail_mass 0 x m
  rw [show x.length=width P N k by simp [x]] at e
  unfold EngineCm.chance
  rw [←e]
  apply lower pos no lt (Fair.measurable_withTail _ _ m)
  intro w hw
  have eq : readPrefix (width P N k) w=x := prefix_eq hw.1 (by simp [x])
  have ok : Thin.wins x=true := (zeros x).mpr (by simp [x])
  have j : Fair.drop (0+x.length) w ∈ E := hw.2
  rw [Nat.zero_add] at j
  simp only [chosen,ite_eq_right gt.ne',attempt,add,eq,run,ok,ite_true]
  exact j

def gate (P : EngineCm f) (N k : ℕ) := Fair.cylinder (Panel.digits N) (List.replicate (width P N k) false)
theorem gate_iff (P : EngineCm f) (N k : ℕ) (w : Stream) : Thin.wins (gateBits P N k w)=true ↔ w ∈ gate P N k := by
  have len : (gateBits P N k w).length=width P N k := by simp [gateBits,readPrefix]
  rw [zeros,len,gate,Fair.cylinder,Set.mem_ofPred,←Nat.add_zero (Panel.digits N),←Fair.covers_drop]
  constructor
  · intro h
    rw [←h]
    exact covers _ _
  · intro h
    exact prefix_eq h (by simp)

def loadCost (P : EngineCm f) (N k : ℕ) (w : Stream) : ℝ≥0∞ := extra P N k w
theorem packet (P : EngineCm f) (N k : ℕ) : loadCost P N k =
    (gate P N k).indicator (fun _ => (2:ℝ≥0∞)^width P N k) := by
  funext w
  by_cases h : w ∈ gate P N k
  · simp [loadCost,extra,(gate_iff P N k w).mpr h,h]
  · simp [loadCost,extra,mt (gate_iff P N k w).mp h,h]

theorem expected_packet (P : EngineCm f) (N k : ℕ) : (∫⁻ w, loadCost P N k w ∂law)=1 := by
  rw [packet,lintegral_indicator (show MeasurableSet (gate P N k) from Fair.measurable_cylinder _ _),
    setLIntegral_const,gate,←ofReal_measureReal,Fair.cylinder_mass,List.length_replicate]
  rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),
    ←ENNReal.ofReal_mul (by positivity),←mul_pow]
  norm_num

theorem averaged (P : EngineCm f) (N : ℕ) :
    Measurable (fun w => (factor P N w:ℝ≥0∞)) ∧
      (∫⁻ w, (factor P N w:ℝ≥0∞) ∂law) = 1+count N := by
  have H (k : ℕ) : Measurable (loadCost P N k) := by
    rw [packet]
    exact measurable_const.indicator (Fair.measurable_cylinder _ _)
  have eq (w : Stream) : (factor P N w:ℝ≥0∞)=1+∑ k ∈ Finset.range (count N),loadCost P N k w := by
    simp [factor,loadCost]
  simp_rw [eq]
  constructor
  · exact measurable_const.add (Finset.measurable_sum _ fun i _ => H i)
  · rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_finsetSum _ (fun i _ => H i)]
    simp [expected_packet]

def meanPrice (P : EngineCm f) (N : ℕ) := 2*base P N*(1+count N)+1
theorem average (P : EngineCm f) {N : ℕ} (pos : 0<N) :
    (Restart.trial (sample P) .flag).meanCap
      (Restart.initial (sample P) (start N)) (2*cap P N+1) ≤ (meanPrice P N:ℝ≥0∞) := by
  let f := fun w => (factor P N w:ℝ≥0∞)
  have m : Measurable f := (averaged P N).1
  calc
    _ ≤ ∫⁻ w, (↑(2*base P N):ℝ≥0∞)*f w+1 ∂law := by
      apply lintegral_mono
      intro w
      obtain ⟨a,b⟩ := sample_exec P N pos w
      obtain ⟨stop,t,h,eq,_⟩ := Status.halts_tag _ (.inl Compact.Stack.flag)
        (Status.Program.paid _ a b)
      change (Restart.trial (sample P) .flag).after (Restart.initial (sample P) (start N)) t w=_ at eq
      have e := Watch.ticks_min (n:=2*cap P N+1) (Restart.trial (sample P) .flag) w
        (Restart.initial (sample P) (start N)) (t:=t) (by rw [eq];exact stop)
      have le : t ≤ 2*base P N *factor P N w+1 := by
        rw [mul_assoc]
        exact h.trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (charge P pos w)))
      simpa only [Machine.truncated,Nat.cast_add,Nat.cast_mul,Nat.cast_one,f] using
        (Nat.cast_le.mpr (e.trans le) : (_:ℝ≥0∞) ≤ _)
    _ = _ := by
      rw [lintegral_add_left (show Measurable (fun w => (↑(2*base P N):ℝ≥0∞)*f w) from measurable_const.mul m),lintegral_const_mul _ m,
        lintegral_const,measure_univ,mul_one]
      simp only [f,(averaged P N).2,meanPrice,Nat.cast_add,Nat.cast_mul,Nat.cast_one]

end BitTape.PanelCm

#print axioms BitTape.PanelCm.positive
#print axioms BitTape.PanelCm.selected
#print axioms BitTape.PanelCm.average
