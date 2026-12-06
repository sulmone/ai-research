module

public import DLP.Algorithm.Recovery
public import DLP.Algorithm.Arithmetic
public import DLP.Algorithm.Driver
public import DLP.Algorithm.Network

@[expose] public section

namespace DLP.Algorithm

open Groundwork Groundwork.Prog DLP.Net DLP.Engine Turing

set_option maxHeartbeats 1000000

/-- The finite-field input promise. The polynomial need not be monic and the
target may be zero. -/
structure Input where
  p : ℕ
  prime : p.Prime
  f : Polynomial (ZMod p)
  irreducible : Irreducible f
  a : AdjoinRoot f
  h : AdjoinRoot f
  nonzero : a ≠ 0

namespace Input

def width (x : Input) : ℕ := bitLength x.p x.f

def limit (x : Input) : ℕ := ordBound x.p x.f

noncomputable def log (x : Input) : Option ℕ :=
  letI : Fact x.p.Prime := ⟨x.prime⟩
  letI : Fact (Irreducible x.f) := ⟨x.irreducible⟩
  dlp x.nonzero x.h

theorem limit_pos (x : Input) : 1 ≤ x.limit := by
  let : Fact x.p.Prime := ⟨x.prime⟩
  let : Fact (Irreducible x.f) := ⟨x.irreducible⟩
  have h := card_pos (f := x.f)
  unfold limit
  rw [ordBound_eq]
  omega

theorem limit_lt (x : Input) : x.limit < 2 ^ x.width := by
  let : Fact x.p.Prime := ⟨x.prime⟩
  let : Fact (Irreducible x.f) := ⟨x.irreducible⟩
  have h := qCard_le_two_pow_bitLength (f := x.f)
  unfold limit ordBound width
  have hm := x.limit_pos
  unfold limit ordBound at hm
  omega

theorem log_zero (x : Input) (hh : x.h = 0) : x.log = none := by
  let : Fact x.p.Prime := ⟨x.prime⟩
  let : Fact (Irreducible x.f) := ⟨x.irreducible⟩
  apply (dlp_eq_none_iff x.nonzero x.h).2
  rw [mem_cyclicSub_iff]
  rintro ⟨i, hi⟩
  exact pow_ne_zero i x.nonzero (hi.trans hh)

theorem log_small (x : Input) (hb : x.width < 2) (hh : x.h ≠ 0) : x.log = some 0 := by
  let : Fact x.p.Prime := ⟨x.prime⟩
  let : Fact (Irreducible x.f) := ⟨x.irreducible⟩
  have hM : x.limit = 1 := by
    have h := x.limit_lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (show x.width ≤ 1 by omega))
    have := x.limit_pos
    omega
  have hM' : Fintype.card (AdjoinRoot x.f) - 1 = 1 := by rw [← ordBound_eq]; exact hM
  have hc : x.h = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one x.h hh
    simpa only [hM', pow_one] using this
  have hm : x.h ∈ cyclicSub x.a := (mem_cyclicSub_iff x.h).mpr ⟨0, by simp [hc]⟩
  obtain ⟨i, hi, _, hmin, _⟩ := dlp_spec x.nonzero x.h hm
  have hz : i = 0 := Nat.eq_zero_of_le_zero (hmin 0 (by simp [hc]))
  exact hi.trans (congrArg some hz)

theorem log_size_le (x : Input) : size x.log ≤ x.width + 2 := by
  let : Fact x.p.Prime := ⟨x.prime⟩
  let : Fact (Irreducible x.f) := ⟨x.irreducible⟩
  by_cases h : x.h ∈ cyclicSub x.a
  · obtain ⟨i, hi, _, _, hd⟩ := dlp_spec x.nonzero x.h h
    have ho : orderOf (Units.mk0 x.a x.nonzero) ≤ x.limit := by
      apply Nat.le_of_dvd x.limit_pos
      rw [limit, ordBound_eq]
      exact orderOf_dvd_ordBound x.a x.nonzero
    change x.log = some i at hi
    rw [hi, size_some, size_nat]
    have hs := Nat.size_le.2 ((hd.trans_le ho).trans x.limit_lt)
    omega
  · have he : x.log = none := (dlp_eq_none_iff x.nonzero x.h).2 h
    simp [he]

end Input

/-- Each request is for one prefix of the same field instance. The decoder tests
the field reduction of the corresponding packed answer. -/
structure PrefixCodec {M : Type} [Enc M] [HasSize M] [Carried M]
    {E : MultiplierEvaluator M} (L : IntervalLayout M E) where
  encode : Input → List Bool
  limit : List Bool → ℕ
  direct : List Bool → Option (Option ℕ)
  request : List Bool × ℕ → List Bool
  nonzero : List Bool × ℕ × ℤ → Bool
  limit_poly : PolyT limit
  direct_poly : PolyT direct
  request_poly : PolyT request
  nonzero_poly : PolyT nonzero
  limit_eq : ∀ i, limit (encode i) = i.limit
  direct_eq : ∀ i, direct (encode i) =
    if i.h = 0 then some none else if i.width < 2 then some (some 0) else none
  input_length : ∃ c d : ℕ, ∀ i, (encode i).length ≤ c * (i.width + 1) ^ d
  request_valid : ∀ i, 2 ≤ i.width → i.h ≠ 0 → ∀ m ≤ i.limit, L.valid (request (encode i, m))
  request_width : ∀ i, 2 ≤ i.width → i.h ≠ 0 → ∀ m ≤ i.limit,
    (L.interval (request (encode i, m))).b = i.width
  decode_eq : ∀ i : Input, 2 ≤ i.width → i.h ≠ 0 → ∀ m ≤ i.limit,
    letI : Fact i.p.Prime := ⟨i.prime⟩
    letI : Fact (Irreducible i.f) := ⟨i.irreducible⟩
    nonzero (encode i, m, (L.interval (request (encode i, m))).packedValue) =
      decide (intervalSum i.a i.h 0 m ≠ 0)

namespace PrefixCodec

variable {M : Type} [Enc M] [HasSize M] [Carried M] {E : MultiplierEvaluator M}
    {L : IntervalLayout M E} (F : PrefixCodec L)

def fuel (F : PrefixCodec L) (x : List Bool) : ℕ := Nat.size (F.limit x - 1)

theorem fuel_eq (x : List Bool) : F.fuel x = Nat.clog 2 (F.limit x) := by
  unfold fuel
  by_cases h : F.limit x = 0
  · simp [h]
  have hle := Nat.le_pow_clog (b := 2) (by decide) (F.limit x)
  have hu : F.limit x - 1 < 2 ^ Nat.clog 2 (F.limit x) := by omega
  have hl := Nat.size_le.1 (le_refl (Nat.size (F.limit x - 1)))
  exact le_antisymm (Nat.size_le.2 hu) (Nat.clog_le_of_le_pow (by omega))

theorem fuel_poly : PolyT F.fuel := by
  have := F.limit_poly
  unfold fuel
  fun_prop

def command (x : List Bool × Search) : Command Search :=
  (F.direct x.1).elim (prefixCommand (F.limit x.1) (F.fuel x.1) x.2) Sum.inl

theorem command_poly : PolyT F.command := by
  have := F.direct_poly
  have := prefixCommand_poly F.limit_poly F.fuel_poly
  unfold command
  fun_prop

def start (F : PrefixCodec L) (x : List Bool) : Search := .inl (F.fuel x + 1, 1)

theorem start_poly : PolyT F.start := by
  have := F.fuel_poly
  unfold start
  fun_prop

/-- Retain the current request while running the counter, and decode the integer
in the output procedure using the original field input and prefix. -/
def queryEngine (N : Stepped (List Bool) ℤ) : Stepped (List Bool × ℕ) Bool where
  σ := (List Bool × ℕ) × N.σ
  init x := (x, N.init (F.request x))
  step s := (s.1, N.step s.2)
  out s := (N.out s.2).map (fun z => F.nonzero (s.1.1, s.1.2, z))

@[instance_reducible] def queryEngine_poly (N : Stepped (List Bool) ℤ) [IsPolyT N] :
    IsPolyT (F.queryEngine N) where
  enc := inferInstanceAs (Enc ((List Bool × ℕ) × N.σ))
  carried := inferInstanceAs (Carried ((List Bool × ℕ) × N.σ))
  init := by
    have := F.request_poly
    have := IsPolyT.init (M := N)
    unfold queryEngine
    dsimp only
    fun_prop
  step := by
    have := IsPolyT.step (M := N)
    unfold queryEngine
    dsimp only
    fun_prop
  out := by
    have := IsPolyT.out (M := N)
    have := F.nonzero_poly
    unfold queryEngine
    dsimp only
    fun_prop

/-- One leading tag followed by the little-endian binary natural. -/
def answerBits : Option ℕ → List Bool := fun o => o.elim [false] (fun n => true :: Nat.bits n)

theorem answerBits_poly : PolyT answerBits := by unfold answerBits; fun_prop

def machine (N : Stepped (List Bool) ℤ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (driver (F.queryEngine N) F.command F.start) answerBits

@[instance_reducible] def machine_poly (N : Stepped (List Bool) ℤ) [IsPolyT N] :
    IsPolyT (F.machine N) := by
  haveI := F.queryEngine_poly N
  haveI := driver_isPolyT (F.queryEngine N) F.command F.command_poly F.start F.start_poly
  exact IsPolyT.mapOut answerBits_poly

private theorem query_reaches (N : Stepped (List Bool) ℤ) (x : List Bool × ℕ) {T R : ℕ}
    {s : N.σ} {z : ℤ} (run : N.Reaches R z s T) :
    (F.queryEngine N).Reaches (size x + R) (F.nonzero (x.1, x.2, z)) (x, s) T := by
  induction run with
  | @halt s t ho hs =>
    refine .halt ?_ (by change size x + size s ≤ size x + R; omega)
    change (N.out s).map _ = _
    rw [ho]
    rfl
  | @step s t ho hs run ih =>
    refine .step ?_ (by change size x + size s ≤ size x + R; omega) ih
    change (N.out s).map _ = _
    rw [ho]
    rfl

theorem runs (N : Stepped (List Bool) ℤ) (i : Input) {T R : ℕ}
    (run : 2 ≤ i.width → i.h ≠ 0 → ∀ m ≤ i.limit,
      N.Runs (F.request (F.encode i, m)) T R (L.family.value (F.request (F.encode i, m)))) :
    (F.machine N).Runs (F.encode i) ((2 * i.width + 1) * (T + 1))
      (6 * (F.encode i).length + 7 * i.width + R + 14) (answerBits i.log) := by
  classical
  let x := F.encode i
  let b := i.width
  let m := i.limit
  let K := Nat.clog 2 m
  have hK : K ≤ b := Nat.clog_le_of_le_pow i.limit_lt.le
  have hm : 1 ≤ m := i.limit_pos
  have hF : F.fuel x = K := (F.fuel_eq x).trans (congrArg (Nat.clog 2) (F.limit_eq i))
  have hs : F.start x = .inl (K + 1, 1) := by simp [start, hF]
  have hX : size x = 2 * x.length + 1 := by
    induction x with
    | nil => rfl
    | cons a xs ih =>
      simp only [size_list, List.map_cons, List.sum_cons, size_bool, List.length_cons] at ih ⊢
      omega
  have small (hr : F.direct x = some i.log) :
      (driver (F.queryEngine N) F.command F.start).Runs x 0 (size i.log + 1) i.log := by
    change (driver (F.queryEngine N) F.command F.start).Reaches _ i.log (launch _ _ x _) _
    have he : F.command (x, F.start x) = .inl i.log := by simp [command, hr]
    unfold launch
    rw [he]
    exact .halt rfl (by change size i.log + 1 ≤ size i.log + 1; rfl)
  have hsout := i.log_size_le
  unfold machine
  apply Stepped.mapOut_runs
  by_cases hh : i.h = 0
  · apply (small (by
      change F.direct (F.encode i) = _
      rw [F.direct_eq, ite_eq_left hh, i.log_zero hh])).mono (by omega)
    change size i.log + 1 ≤ 6 * x.length + 7 * b + R + 14
    omega
  by_cases hb : 2 ≤ b
  swap
  · apply (small (by
      change F.direct (F.encode i) = _
      have hsmall : i.width < 2 := Nat.lt_of_not_ge hb
      rw [F.direct_eq, ite_eq_right hh, ite_eq_left hsmall, i.log_small hsmall hh])).mono (by omega)
    change size i.log + 1 ≤ 6 * x.length + 7 * b + R + 14
    omega
  let : Fact i.p.Prime := ⟨i.prime⟩
  let : Fact (Irreducible i.f) := ⟨i.irreducible⟩
  let c : ℕ → ℕ := fun q => if intervalSum i.a i.h 0 q = 0 then 0 else 1
  have hc : recover c m = i.log := by
    have h := recover_correct i.a i.h i.nonzero c (by intros; rfl)
    rw [ite_eq_right hh] at h
    exact h
  have hcmd : (fun s => F.command (x,s)) = prefixCommand m K := by
    have h : F.direct x = none := by
      change F.direct (F.encode i) = none
      rw [F.direct_eq, ite_eq_right hh, ite_eq_right (Nat.not_lt_of_ge hb)]
    funext s
    simp [command, h, hF, x, F.limit_eq, m]
  have htrace := recover_dialogue c m
  rw [hc, ← hcmd, ← hs] at htrace
  have hqrun (q : ℕ) (hq : q ≤ m) : (F.queryEngine N).Runs (x,q) T (size x + b + 1 + R) (c q != 0) := by
    have h := F.query_reaches N (x,q) (run hb hh q hq)
    have hn : F.nonzero (x,q,L.family.value (F.request (x,q))) = (c q != 0) := by
      change F.nonzero (x,q,(L.interval (F.request (x,q))).packedValue) = _
      rw [F.decode_eq i hb hh q hq]
      by_cases hz : intervalSum i.a i.h 0 q = 0 <;> simp [c, hz]
    rw [hn] at h
    apply h.mono le_rfl
    simp only [size_prod, size_nat]
    have := Nat.size_le.2 (hq.trans_lt i.limit_lt)
    omega
  have hK' : K + 1 < 2 ^ (b + 1) :=
    (Nat.add_le_add_right hK 1).trans_lt Nat.lt_two_pow_self
  have hcommands (s : Search) (q : ℕ) (zero hit : Search) (hvalid : s.Valid m K)
      (h : F.command (x,s) = .inr (q,zero,hit)) :
      q ≤ m ∧ size zero + size hit ≤ 6 * b + 10 ∧ zero.Valid m K ∧ hit.Valid m K := by
    have he : prefixCommand m K s = .inr (q,zero,hit) := congrFun hcmd s ▸ h
    obtain ⟨hq, hz, hh⟩ := prefixCommand_valid hvalid he
    have hZ := Search.size_le hz i.limit_lt hK'
    have hH := Search.size_le hh i.limit_lt hK'
    exact ⟨hq, by omega, hz, hh⟩
  have hRun := driver_runs (F.queryEngine N) F.command F.start htrace
    (by rw [hs]; exact ⟨le_rfl, hm⟩) hqrun hcommands (by omega : size i.log ≤ 6 * b + 10)
  apply hRun.mono
  · exact Nat.mul_le_mul_right _ (recover_query_bound (p := i.p) (f := i.f) c)
  · change size x + (6 * b + 10) + (size x + b + 1 + R) + 1 ≤ 6 * x.length + 7 * b + R + 14
    omega

end PrefixCodec
end DLP.Algorithm
