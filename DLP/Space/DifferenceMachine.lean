module

public import DLP.Space.DifferenceGrid
public import ClauseBound.Inst.RecArith
public import ToTuring.Lib.List2
public import ToTuring.Poly.Basic
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace DLP.Space

open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.Inst.Rec Finset

/-- A unary target exponent for each variable and a list of rows of integer coefficients. -/
abbrev DifferenceInput := List (List Unit) × List (List ℤ)

def radixProduct (d : List (List Unit)) : ℕ :=
  ((d.map fun u => (u.length : ℤ) + 1).prod).natAbs

private theorem radixProduct_cons (u : List Unit) (d : List (List Unit)) :
    radixProduct (u :: d) = (u.length + 1) * radixProduct d := by
  simp only [radixProduct, List.map_cons, List.prod_cons, Int.natAbs_mul]
  have h : ((u.length : ℤ) + 1).natAbs = u.length + 1 := by
    rw [← Int.natCast_succ, Int.natAbs_natCast]
  rw [h]

def cap (d : List (List Unit)) (i : ℕ) : ℕ := (d.getD i []).length

def digit (d : List (List Unit)) (j i : ℕ) : ℕ :=
  (j / radixProduct (d.take i)) % (cap d i + 1)

private theorem digit_le (d : List (List Unit)) (j i : ℕ) : digit d j i ≤ cap d i :=
  Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))

private theorem gridPoint_eq_digit (d : List (List Unit)) (j : ℕ) (i : Fin d.length) :
    gridPoint (fun k : Fin d.length => cap d k.val) j i = digit d j i.val := by
  induction d generalizing j with
  | nil => exact Fin.elim0 i
  | cons u d ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [gridPoint, digit, radixProduct]
    · change gridPoint (fun k : Fin d.length => cap d k.val) (j / (u.length + 1)) k = _
      rw [ih]
      unfold digit cap
      rw [Fin.val_succ, List.take_succ_cons, radixProduct_cons, Nat.div_div_eq_div_mul]
      rfl

private theorem gridCount_eq_radixProduct (d : List (List Unit)) :
    gridCount (fun k : Fin d.length => cap d k.val) = radixProduct d := by
  induction d with
  | nil => simp [gridCount, radixProduct]
  | cons u d ih =>
    change (∏ i : Fin (d.length + 1), (cap (u :: d) i.val + 1)) = _
    rw [Fin.prod_univ_succ, radixProduct_cons]
    change (u.length + 1) * gridCount (fun k : Fin d.length => cap d k.val) = _
    rw [ih]

def weight (d : List (List Unit)) (j : ℕ) : ℤ :=
  prodL d.length fun i =>
    powZ (-1) (cap d i - digit d j i) * chooseZ (cap d i : ℤ) (min (digit d j i) (cap d i))

def pointValue (d : List (List Unit)) (j : ℕ) (row : List ℤ) : ℤ :=
  sumR d.length fun i => row.getD i 0 * (digit d j i : ℤ)

def sample (p : DifferenceInput × ℕ) : ℤ :=
  weight p.1.1 p.2 * (p.1.2.map (pointValue p.1.1 p.2)).prod

private theorem radixProduct_poly : PolyT radixProduct := by
  unfold radixProduct
  fun_prop

private theorem cap_list_poly : PolyT fun p : List (List Unit) × ℕ => cap p.1 p.2 := by
  unfold cap
  fun_prop

private theorem digit_poly : PolyT fun p : List (List Unit) × ℕ × ℕ => digit p.1 p.2.1 p.2.2 := by
  unfold digit
  have hr : PolyT fun p : List (List Unit) × ℕ × ℕ => radixProduct (p.1.take p.2.2) :=
    radixProduct_poly.comp (by fun_prop)
  have hc := cap_list_poly.comp
    (g := fun p : List (List Unit) × ℕ × ℕ => (p.1, p.2.2)) (by fun_prop)
  exact PolyT.mod (PolyT.div (PolyT.id'.snd.fst) hr) (hc.add (PolyT.const 1))

private theorem weight_poly : PolyT fun p : List (List Unit) × ℕ => weight p.1 p.2 := by
  unfold weight
  refine prodL_polyT (Unary.of_length (by fun_prop)) ?_
  let T := (List (List Unit) × ℕ) × ℕ
  have hl : PolyT fun p : T => p.1.1.getD p.2 ([] : List Unit) := by fun_prop
  have hc : Unary fun p : T => cap p.1.1 p.2 := Unary.of_length hl
  have hd : PolyT fun p : T => digit p.1.1 p.1.2 p.2 := by
    exact digit_poly.comp (g := fun p : T => (p.1.1, p.1.2, p.2)) (by fun_prop)
  have hcp := hc.poly
  have hsub : Unary fun p : T => cap p.1.1 p.2 - digit p.1.1 p.1.2 p.2 :=
    Unary.of_le hc (by fun_prop) (fun _ => Nat.sub_le _ _)
  have hm := unary_min_right hd hc
  fun_prop

private theorem pointValue_poly :
    PolyT fun p : List (List Unit) × ℕ × List ℤ => pointValue p.1 p.2.1 p.2.2 := by
  unfold pointValue
  refine sumR_polyT (Unary.of_length (by fun_prop)) ?_
  let T := (List (List Unit) × ℕ × List ℤ) × ℕ
  have hd : PolyT fun p : T => digit p.1.1 p.1.2.1 (min p.2 p.1.1.length) :=
    digit_poly.comp (g := fun p : T => (p.1.1, p.1.2.1, min p.2 p.1.1.length)) (by fun_prop)
  fun_prop

private theorem sample_poly : PolyT sample := by
  unfold sample
  have hw := weight_poly.comp (g := fun p : DifferenceInput × ℕ => (p.1.1, p.2)) (by fun_prop)
  have hp := pointValue_poly.comp
    (g := fun p : (DifferenceInput × ℕ) × List ℤ => (p.1.1.1, p.1.2, p.2)) (by fun_prop)
  fun_prop

noncomputable def targetExponent (p : DifferenceInput) : Fin p.1.length →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => cap p.1 i.val)

def coefficientRows (p : DifferenceInput) : List (Fin p.1.length → ℤ) :=
  p.2.map fun row i => row.getD i.val 0

/-- The homogeneous polynomial supplied as rows of coefficients. -/
noncomputable def formProduct (p : DifferenceInput) : MvPolynomial (Fin p.1.length) ℤ :=
  ((coefficientRows p).map fun a => ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i).prod

noncomputable def weightedSample (p : DifferenceInput) (x : Fin p.1.length → ℕ) : ℤ :=
  differenceWeight (targetExponent p) x * ((coefficientRows p).map fun a => ∑ i, a i * (x i : ℤ)).prod

private theorem sample_eq_term (p : DifferenceInput) (j : ℕ) :
    sample (p, j) = weightedSample p (gridPoint (targetExponent p) j) := by
  have hex : (targetExponent p : Fin p.1.length → ℕ) = fun i => cap p.1 i.val := rfl
  have hpow (k : ℕ) : powZ (-1) k = (-1 : ℤ) ^ k := by
    simp [powZ, prodL_eq]
  unfold weightedSample sample weight pointValue differenceWeight coefficientRows
  simp only [hex, List.map_map, Function.comp_def, sumR_eq, prodL_eq, hpow, chooseZ_eq, Ring.choose_natCast]
  simp_rw [gridPoint_eq_digit, min_eq_left (digit_le _ _ _)]
  simp only [← Fin.prod_univ_eq_prod_range, ← Fin.sum_univ_eq_sum_range]

/-- A certified machine for the numerator of the tensor product of differences. -/
def differenceMachine : Stepped DifferenceInput ℤ :=
  Stepped.sumRange (fun p => radixProduct p.1) (Stepped.ofFun sample)

theorem differenceMachine_poly : Nonempty (IsPolyT differenceMachine) := by
  let : IsPolyT (Stepped.ofFun sample) := IsPolyT.ofFun sample_poly
  exact ⟨IsPolyT.sumRange (radixProduct_poly.comp (by fun_prop))⟩

/-- Counted time and exact output of the coefficient kernel. V bounds the magnitude of a
weighted grid sample. The binary counter and accumulator only use its bit size. -/
theorem differenceMachine_runs (p : DifferenceInput) (V : ℕ)
    (hd : p.2.length ≤ ∑ i, targetExponent p i)
    (hV : ∀ x ∈ differenceGrid (targetExponent p), (weightedSample p x).natAbs ≤ V) :
    differenceMachine.Runs p (2 * gridCount (targetExponent p))
      (2 * (size p + size (gridCount (targetExponent p))) + size (gridCount (targetExponent p) * V) + size V + 2)
      ((differenceScale (targetExponent p) : ℤ) * (formProduct p).coeff (targetExponent p)) := by
  have he : differenceMachine = gridSumMachine (fun p : DifferenceInput => p.1.length) (fun p => targetExponent p) weightedSample := by
    unfold differenceMachine gridSumMachine
    congr
    · funext p
      exact (gridCount_eq_radixProduct p.1).symm
    · funext p
      exact sample_eq_term p.1 p.2
  rw [he]
  have hr := gridSumMachine_runs (fun p : DifferenceInput => p.1.length) (fun p => targetExponent p) weightedSample p V hV
  have hcoeff := difference_linear_product (coefficientRows p) (targetExponent p)
    (by simpa only [coefficientRows, List.length_map] using hd)
  change ∑ x ∈ differenceGrid (targetExponent p), weightedSample p x =
    (differenceScale (targetExponent p) : ℤ) * (formProduct p).coeff (targetExponent p) at hcoeff
  exact hcoeff ▸ hr

/-- All states and the output numerator have a uniform polynomial bit bound in the
encoded grid and matrix input. -/
theorem differenceMachine_polyRoom :
    ∃ room, PB room ∧ ∀ (p : DifferenceInput),
      p.2.length ≤ (∑ i, targetExponent p i) →
      let z := (differenceScale (targetExponent p) : ℤ) * (formProduct p).coeff (targetExponent p)
      differenceMachine.Runs p (2 * gridCount (targetExponent p)) (room (size p)) z ∧
        size z ≤ room (size p) := by
  have hrp : PolyT (fun p : DifferenceInput => radixProduct p.1) :=
    radixProduct_poly.comp (by fun_prop)
  obtain ⟨r, hr, hrmono, hrle⟩ := hrp.len_bound
  obtain ⟨b, hb, hbmono, hble⟩ := sample_poly.len_bound
  let r' n := r (7 * n)
  let b' n := b (7 * n + r' n + 2)
  let room n := 2 * n + 3 * r' n + 2 * b' n + 10
  have h7 : PB fun n => 7 * n := (PB.const 7).mul PB.id'
  have hr' : PB r' := hr.comp h7
  have hb' : PB b' := hb.comp ((h7.add hr').add (PB.const 2))
  refine ⟨room, (((((PB.const 2).mul PB.id').add ((PB.const 3).mul hr')).add
    ((PB.const 2).mul hb')).add (PB.const 10)), ?_⟩
  intro p hd z
  let d := targetExponent p
  let N := gridCount d
  let n := size p
  let e := b' n
  let V := 2 ^ e
  have hlen : len p ≤ 7 * n := by have := Carried.le p; omega
  have hNlen : len N ≤ r' n := by
    change len (gridCount (fun i : Fin p.1.length => cap p.1 i.val)) ≤ r (7 * n)
    rw [gridCount_eq_radixProduct]
    exact (hrle p).trans (hrmono hlen)
  have hNsize : N.size ≤ r' n := by rw [len_nat] at hNlen; omega
  have hvsize : V.size ≤ e + 1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    change V < V * 2
    have hv : 0 < V := Nat.two_pow_pos _
    omega
  have hNv : (N * V).size ≤ r' n + e := by
    apply Nat.size_le.mpr
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right
      ((Nat.size_le.mp hNsize)) (Nat.two_pow_pos e)
  have hV : ∀ x ∈ differenceGrid d, (weightedSample p x).natAbs ≤ V := by
    intro x hx
    have hd' : ∀ i, x i ≤ d i := by
      simpa [differenceGrid, Fintype.mem_piFinset] using hx
    let j := gridIndex d x
    have hj : j < N := gridIndex_lt d x hd'
    have hx' : gridPoint d j = x := gridPoint_index d x hd'
    have hlenj : len j ≤ len N := by
      rw [len_nat, len_nat]
      have := Nat.size_le_size hj.le
      omega
    have hlenpair : len (p, j) ≤ 7 * n + r' n + 2 := by rw [len_pair]; omega
    have hvlen := (hble (p, j)).trans (hbmono hlenpair)
    rw [len_int] at hvlen
    change 3 * (sample (p, j)).natAbs.size + 5 ≤ e at hvlen
    have hbits : (sample (p, j)).natAbs.size ≤ e := by omega
    rw [sample_eq_term, hx'] at hbits
    exact (Nat.size_le.mp hbits).le
  have hruns := differenceMachine_runs p V hd hV
  constructor
  · exact hruns.mono le_rfl (by
      change 2 * (n + (N.size + 1)) + ((N * V).size + 1) + (V.size + 1) + 2 ≤ room n
      change _ ≤ 2 * n + 3 * r' n + 2 * e + 10
      omega)
  · have h := difference_linear_product (coefficientRows p) d (by simpa only [coefficientRows, List.length_map] using hd)
    change ∑ x ∈ differenceGrid d, weightedSample p x = z at h
    rw [← sum_gridPoint] at h
    have hab := Stepped.natAbs_sum_le (fun j => weightedSample p (gridPoint d j)) V N
      (fun j _ => hV _ (by
        simpa [differenceGrid, Fintype.mem_piFinset] using gridPoint_le d j))
    rw [h] at hab
    have hsize := (Nat.size_le_size hab).trans hNv
    change z.natAbs.size + 1 ≤ room n
    change _ ≤ 2 * n + 3 * r' n + 2 * e + 10
    omega

def scale (d : List (List Unit)) : ℕ :=
  ((d.map fun u => (factN u.length : ℤ)).prod).natAbs

private theorem scale_eq (d : List (List Unit)) :
    scale d = differenceScale (fun i : Fin d.length => cap d i.val) := by
  induction d with
  | nil => simp [scale, differenceScale]
  | cons u d ih =>
    change scale (u :: d) = ∏ i : Fin (d.length + 1), (cap (u :: d) i.val).factorial
    rw [Fin.prod_univ_succ]
    change _ = u.length.factorial * differenceScale (fun i : Fin d.length => cap d i.val)
    rw [← ih]
    simp [scale, Int.natAbs_mul, factN_eq]

def normalize (p : DifferenceInput × ℤ) : ℤ :=
  let q := (p.2.natAbs / scale p.1.1 : ℕ)
  if p.2 < 0 then -(q : ℤ) else (q : ℤ)

set_option maxHeartbeats 1500000 in
private theorem normalize_poly : PolyT normalize := by
  have hf : PolyT fun u : List Unit => (factN u.length : ℤ) :=
    PolyT.natCast (factN_polyT (Unary.of_length PolyT.id'))
  have hs : PolyT scale := by
    unfold scale
    have hsnd : PolyT (fun p : List (List Unit) × List Unit => p.2) := PolyT.id'.snd
    have hentry : PolyT fun p : List (List Unit) × List Unit => (factN p.2.length : ℤ) :=
      hf.comp hsnd
    have hmap : PolyT fun d : List (List Unit) => d.map fun u => (factN u.length : ℤ) :=
      PolyT.map (f := fun (_ : List (List Unit)) (u : List Unit) => (factN u.length : ℤ))
        hentry (PolyT.id' : PolyT (@id (List (List Unit))))
    exact PolyT.natAbs (prodZ_polyT hmap)
  unfold normalize
  let T := DifferenceInput × ℤ
  have hp : PolyT fun p : T => scale p.1.1 := hs.comp PolyT.id'.fst.fst
  have hq : PolyT fun p : T => (p.2.natAbs / scale p.1.1 : ℕ) :=
    PolyT.div (PolyT.natAbs PolyT.id'.snd) hp
  exact PolyT.ite' (PolyT.decide_ltZ PolyT.id'.snd (PolyT.const 0))
    (PolyT.negZ (PolyT.natCast hq)) (PolyT.natCast hq)

private theorem normalize_scaled (p : DifferenceInput) (z : ℤ) :
    normalize (p, (differenceScale (targetExponent p) : ℤ) * z) = z := by
  let q := differenceScale (targetExponent p)
  have hq : 0 < q := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  have hqi : (0 : ℤ) < q := by exact_mod_cast hq
  have hs : scale p.1 = q := scale_eq p.1
  unfold normalize
  change (if (q : ℤ) * z < 0 then
      -((((q : ℤ) * z).natAbs / scale p.1 : ℕ) : ℤ)
    else ((((q : ℤ) * z).natAbs / scale p.1 : ℕ) : ℤ)) = z
  rw [hs, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ hq]
  by_cases hz : z < 0
  · rw [ite_eq_left (mul_neg_of_pos_of_neg hqi hz), Int.ofNat_natAbs_of_nonpos hz.le, neg_neg]
  · rw [ite_eq_right (not_lt_of_ge (mul_nonneg hqi.le (Int.not_lt.mp hz))),
      Int.natAbs_of_nonneg (Int.not_lt.mp hz)]

/-- An exact coefficient evaluator. It divides the streamed numerator by the
product of the factorials of the entries of the target exponent. -/
def coefficientMachine : Stepped DifferenceInput ℤ :=
  Stepped.bind differenceMachine (Stepped.ofFun normalize)

theorem coefficientMachine_poly : Nonempty (IsPolyT coefficientMachine) := by
  obtain ⟨h⟩ := differenceMachine_poly
  let : IsPolyT (Stepped.ofFun normalize) := IsPolyT.ofFun normalize_poly
  exact ⟨IsPolyT.bind⟩

/-- Exact coefficient output, polynomial room, and two counted steps per grid point
plus two for normalization. -/
theorem coefficientMachine_runs :
    ∃ room, PB room ∧ ∀ (p : DifferenceInput),
      p.2.length ≤ (∑ i, targetExponent p i) →
      coefficientMachine.Runs p (2 * gridCount (targetExponent p) + 2) (room (size p))
        ((formProduct p).coeff (targetExponent p)) := by
  obtain ⟨r, hr, h⟩ := differenceMachine_polyRoom
  let room n := n + r n + 2
  refine ⟨room, (PB.id'.add hr).add (PB.const 2), fun p hp => ?_⟩
  let d := targetExponent p
  let z := (formProduct p).coeff d
  let w := (differenceScale d : ℤ) * z
  obtain ⟨hnum, hsize⟩ := h p hp
  have hq : 0 < differenceScale d := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  have hzle : z.natAbs ≤ w.natAbs := by
    change z.natAbs ≤ ((differenceScale d : ℤ) * z).natAbs
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ hq
  have hzn : size z ≤ size w := Nat.succ_le_succ (Nat.size_le_size hzle)
  have he : normalize (p, w) = z := normalize_scaled p z
  have hn := Stepped.ofFun_runs normalize (p, w)
  rw [he] at hn
  have hb := Stepped.bind_runs hnum hn
  refine hb.mono (by omega) ?_
  change max (size p + r (size p)) (max (size p + size w) (size z) + 1) + 1 ≤
    size p + r (size p) + 2
  change size w ≤ r (size p) at hsize
  omega

/-- On signed grids dominated by two Appendix B partitions, the exact coefficient
machine takes single-exponential counted time and polynomial room. -/
theorem coefficientMachine_runs_signed :
    ∃ c room, PB room ∧ ∀ (lam : ℕ), 1 ≤ lam → ∀ (S T : Multiset ℕ),
      0 ∉ S → 0 ∉ T → S.sum ≤ 4 * AppHalfPieces.hOf lam → T.sum ≤ 4 * AppHalfPieces.hOf lam →
      ∀ (p : DifferenceInput) (e : Fin p.1.length ≃ ({j // j ∈ S.toFinset} ⊕ {j // j ∈ T.toFinset})),
        (∀ i, targetExponent p i ≤ signedCaps S T (e i)) →
        p.2.length ≤ (∑ i, targetExponent p i) →
        coefficientMachine.Runs p (2 ^ (c * lam)) (room (size p))
          ((formProduct p).coeff (targetExponent p)) := by
  obtain ⟨c, hc⟩ := signedGrid_halfPieces_time
  obtain ⟨room, hroom, hrun⟩ := coefficientMachine_runs
  refine ⟨c + 2, room, hroom, fun lam hlam S T hS hT hSm hTm p e he hp => ?_⟩
  have hcard : gridCount (targetExponent p) =
      (differenceGrid fun j => targetExponent p (e.symm j)).card := by
    rw [differenceGrid_card, gridCount]
    exact Fintype.prod_equiv e _ _ (fun i => by rw [e.symm_apply_apply])
  have hN : gridCount (targetExponent p) ≤ 2 ^ (c * lam) := by
    rw [hcard]
    exact hc lam hlam S T hS hT hSm hTm _ (fun j => by simpa using he (e.symm j))
  have h2 : 4 ≤ 2 ^ (2 * lam) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2 * lam)
  have h1 : 1 ≤ 2 ^ (c * lam) := Nat.one_le_two_pow
  refine (hrun p hp).mono ?_ le_rfl
  rw [Nat.add_mul, pow_add]
  exact (show 2 * gridCount (targetExponent p) + 2 ≤ 2 ^ (c * lam) * 4 by omega).trans
    (Nat.mul_le_mul_left _ h2)

end DLP.Space
