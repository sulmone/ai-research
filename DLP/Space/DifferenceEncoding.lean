module

public import DLP.Space.DifferenceMachine
public import ClauseBound.Inst.CertHalfPart

@[expose] public section

namespace DLP.Space

open Groundwork Groundwork.Prog Finset ClauseBound.Inst.Half

/-- Count the mixed-radix points from the list of upper bounds. -/
def gridRadix (bounds : List ℕ) : ℕ :=
  (bounds.map fun x : ℕ => (x : ℤ) + 1).prod.natAbs

/-- Read one mixed-radix point without building the grid. -/
def gridDigits (bounds : List ℕ) (index : ℕ) : List ℕ :=
  (List.range bounds.length).map fun i =>
    (index / gridRadix (bounds.take i)) % (bounds.getD i 0 + 1)

private theorem gridRadix_cons (n : ℕ) (bounds : List ℕ) :
    gridRadix (n :: bounds) = (n + 1) * gridRadix bounds := by
  simp only [gridRadix, List.map_cons, List.prod_cons, Int.natAbs_mul]
  have h : ((n : ℤ) + 1).natAbs = n + 1 := by omega
  rw [h]

theorem gridRadix_eq (bounds : List ℕ) :
    gridRadix bounds = gridCount (fun i : Fin bounds.length => bounds.getD i.val 0) := by
  induction bounds with
  | nil => simp [gridRadix, gridCount]
  | cons n bounds ih =>
    rw [gridRadix_cons, ih]
    change (n + 1) * (∏ i : Fin bounds.length, (bounds.getD i.val 0 + 1)) =
      ∏ i : Fin (bounds.length + 1), ((n :: bounds).getD i.val 0 + 1)
    rw [Fin.prod_univ_succ]
    rfl

theorem gridDigits_length (bounds : List ℕ) (index : ℕ) :
    (gridDigits bounds index).length = bounds.length := by simp [gridDigits]

theorem gridDigits_getD (bounds : List ℕ) (index : ℕ) (i : Fin bounds.length) :
    (gridDigits bounds index).getD i.val 0 =
      gridPoint (fun k : Fin bounds.length => bounds.getD k.val 0) index i := by
  rw [gridDigits, getD_map_range _ _ i.isLt]
  induction bounds generalizing index with
  | nil => exact Fin.elim0 i
  | cons n bounds ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [gridRadix, gridPoint]
    · change _ = gridPoint (fun k : Fin bounds.length => bounds.getD k.val 0) (index / (n + 1)) j
      rw [← ih, Fin.val_succ, List.take_succ_cons, gridRadix_cons, Nat.div_div_eq_div_mul]
      rfl

theorem gridRadix_polyT : PolyT gridRadix := by
  unfold gridRadix
  fun_prop

theorem gridDigits_polyT : PolyT fun p : List ℕ × ℕ => gridDigits p.1 p.2 := by
  unfold gridDigits
  refine PolyT.map ?_ (PolyT.range (Unary.of_length PolyT.id'.fst))
  let T := (List ℕ × ℕ) × ℕ
  have hp := gridRadix_polyT.comp (g := fun p : T => p.1.1.take p.2)
    (by fun_prop)
  exact PolyT.mod (PolyT.div (PolyT.id'.fst.snd) hp)
    ((PolyT.getD PolyT.id'.fst.fst PolyT.id'.snd (PolyT.const 0)).add (PolyT.const 1))

/-- Encode one exponent list and the rows of the linear forms for the
coefficient machine. -/
def encodeCoefficient (powers : List ℕ) (rows : List (List ℤ)) : DifferenceInput :=
  (powers.map fun n => List.replicate n (), rows)

theorem encodeCoefficient_width (powers : List ℕ) (rows : List (List ℤ)) :
    (encodeCoefficient powers rows).1.length = powers.length := by simp [encodeCoefficient]

theorem targetExponent_encode (powers : List ℕ) (rows : List (List ℤ))
    (i : Fin (encodeCoefficient powers rows).1.length) :
    targetExponent (encodeCoefficient powers rows) i = powers.getD i.val 0 := by
  have hi : i.val < powers.length :=
    i.isLt.trans_le (encodeCoefficient_width powers rows).le
  change ((powers.map fun n => List.replicate n ()).getD i.val []).length = _
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem encodeCoefficient_polyT {α : Type} [Enc α] {powers : α → List ℕ}
    {rows : α → List (List ℤ)} (hp : PolyT powers) (hr : PolyT rows)
    (hd : Unary fun p : α × ℕ => (powers p.1).getD p.2 0) :
    PolyT fun x => encodeCoefficient (powers x) (rows x) := by
  have h : PolyT fun x => (List.range (powers x).length).map fun i =>
      List.replicate ((powers x).getD i 0) () :=
    PolyT.map hd (PolyT.range (Unary.of_length hp))
  refine PolyT.prodMk (h.congr fun x => ?_) hr
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hq : i < (powers x).length := by simpa using hj
    simp [List.getElem?_eq_getElem hq]

theorem encodeCoefficient_count (powers : List ℕ) (rows : List (List ℤ)) :
    gridCount (targetExponent (encodeCoefficient powers rows)) = gridRadix powers := by
  rw [gridRadix_eq]
  exact Fintype.prod_equiv (finCongr (encodeCoefficient_width powers rows)) _ _
    (fun i => congrArg (· + 1) (targetExponent_encode powers rows i))

theorem encodeCoefficient_degree (powers : List ℕ) (rows : List (List ℤ)) :
    (∑ i, targetExponent (encodeCoefficient powers rows) i) = powers.sum := by
  calc
    _ = ∑ i : Fin powers.length, powers.getD i.val 0 :=
      Fintype.sum_equiv (finCongr (encodeCoefficient_width powers rows)) _ _
        (fun i => targetExponent_encode powers rows i)
    _ = powers.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := powers), List.sum_ofFn]
      exact Finset.sum_congr rfl (fun i _ => List.getD_eq_getElem _ _ i.isLt)

theorem gridDigits_radix_le (bounds : List ℕ) (index : ℕ) :
    gridRadix (gridDigits bounds index) ≤ gridRadix bounds := by
  rw [gridRadix_eq, gridRadix_eq]
  unfold gridCount
  refine (Fintype.prod_equiv (finCongr (gridDigits_length bounds index)) _
    (fun i => gridPoint (fun j : Fin bounds.length => bounds.getD j.val 0) index i + 1)
    ?_).le.trans ?_
  · exact fun i => congrArg (· + 1) (gridDigits_getD bounds index
      (finCongr (gridDigits_length bounds index) i))
  · exact prod_le_prod fun i _ => Nat.succ_le_succ (gridPoint_le _ _ i)

end DLP.Space
