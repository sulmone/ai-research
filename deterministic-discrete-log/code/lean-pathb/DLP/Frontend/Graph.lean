/- SPDX-License-Identifier: Apache-2.0 -/
import DLP.Frontend.Greedy
import DLP.Algorithm.Multiplier
import Mathlib.Data.Nat.Pairing

namespace DLP.Frontend
open Groundwork Groundwork.PolyT DLP.Net DLP.Net.NetGraph DLP.Algorithm

set_option maxHeartbeats 1800000
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option allowUnsafeReducibility true
attribute [local reducible] DLP.Net.NetGraph.join DLP.Net.NetGraph.rename DLP.Net.NetGraph.V

open private DLP.Net.truthTable DLP.Net.borrowCode DLP.Net.splitCode DLP.Net.subdivideCode
  from DLP.Net.Procs.Assembly
open private DLP.Net.listSigma DLP.Net.listSigma_nodup DLP.Net.listSigma_complete from DLP.Net.Numbering
open private DLP.Net.NetGraph.splitOrient from DLP.Net.Equality

private theorem ofFn_cast {α : Type} {n m : ℕ} (h : n = m) (f : Fin m → α) :
    List.ofFn (fun i : Fin n => f (Fin.cast h i)) = List.ofFn f := by
  cases h
  rfl

private theorem numberFin_rows {α : Type} (n : ℕ) (f : Fin n → α) :
    List.ofFn (fun i => f (numberFin n i)) = List.ofFn f := by
  simp [numberFin]

private theorem numberSum_rows {A B α : Type} [Fintype A] [Fintype B]
    (a : Fin (Fintype.card A) ≃ A) (b : Fin (Fintype.card B) ≃ B) (f : A ⊕ B → α) :
    List.ofFn (fun i => f (numberSum a b i)) =
      List.ofFn (fun i => f (.inl (a i))) ++ List.ofFn (fun i => f (.inr (b i))) := by
  rw [← List.ofFn_fin_append]
  change List.ofFn (fun i => f ((Equiv.sumCongr a b)
    (finSumFinEquiv.symm (Fin.cast Fintype.card_sum i)))) = _
  rw [ofFn_cast Fintype.card_sum (fun i => f ((Equiv.sumCongr a b) (finSumFinEquiv.symm i)))]
  apply congrArg List.ofFn
  funext i
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i <;> simp [Function.comp_def, Fin.append]

private theorem numberSum_rows_comp {A B α : Type} [Fintype A] [Fintype B]
    (a : Fin (Fintype.card A) ≃ A) (b : Fin (Fintype.card B) ≃ B) (f : A ⊕ B → α) :
    List.ofFn (f ∘ numberSum a b) =
      List.ofFn (fun i => f (.inl (a i))) ++ List.ofFn (fun i => f (.inr (b i))) :=
  numberSum_rows a b f

private theorem finProduct_rows {α : Type} (m n : ℕ) (f : Fin m → Fin n → α) :
    List.ofFn (fun i : Fin (m*n) => f (i.divNat) (i.modNat)) =
      (List.finRange m).flatMap (fun i => List.ofFn (f i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      ← ih (fun i => f i.succ), ← List.ofFn_fin_append]
    -- Use an equality with the initial block first.
    have hcast : n + m*n = (m+1)*n := by rw [Nat.succ_mul, Nat.add_comm]
    rw [← ofFn_cast hcast (fun i : Fin ((m+1)*n) => f i.divNat i.modNat)]
    apply congrArg List.ofFn
    funext i
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
    · rw [show finSumFinEquiv (.inl j : Fin n ⊕ Fin (m*n)) = j.castAdd _ from rfl, Fin.append_left]
      congr 1 <;> apply Fin.ext
      · change j.val / n = 0
        exact Nat.div_eq_of_lt j.isLt
      · change j.val % n = j.val
        exact Nat.mod_eq_of_lt j.isLt
    · rw [show finSumFinEquiv (.inr j : Fin n ⊕ Fin (m*n)) = j.natAdd _ from rfl, Fin.append_right]
      have hn : 0 < n := by
        by_contra! h
        have hj := j.isLt
        simpa [Nat.eq_zero_of_le_zero h] using hj
      congr 1 <;> apply Fin.ext
      · change (n + j.val) / n = j.val / n + 1
        simpa [Nat.add_comm] using Nat.add_mul_div_left j.val 1 hn
      · change (n + j.val) % n = j.val % n
        simpa [Nat.add_comm] using Nat.add_mul_mod_self_left j.val n 1

private theorem numberProd_rows {A B α : Type} [Fintype A] [Fintype B]
    (a : Fin (Fintype.card A) ≃ A) (b : Fin (Fintype.card B) ≃ B) (f : A × B → α) :
    List.ofFn (fun i => f (numberProd a b i)) =
      (List.ofFn a).flatMap (fun x => List.ofFn fun j => f (x,b j)) := by
  have he : List.ofFn (fun i => f (numberProd a b i)) = List.ofFn
      (fun i : Fin (Fintype.card A * Fintype.card B) => f (a i.divNat, b i.modNat)) := by
    change List.ofFn (fun i => (fun j : Fin (Fintype.card A * Fintype.card B) =>
      f (a j.divNat, b j.modNat)) (Fin.cast (Fintype.card_prod A B) i)) = _
    exact ofFn_cast (Fintype.card_prod A B) (fun i => f (a i.divNat, b i.modNat))
  rw [he, finProduct_rows _ _ (fun i j => f (a i,b j))]
  rw [show List.ofFn a = (List.finRange _).map a from List.ofFn_eq_map, List.flatMap_map]

private theorem numberSigma_rows {A α : Type} [Fintype A] [DecidableEq A]
    (a : Fin (Fintype.card A) ≃ A) (n : A → ℕ) (f : (Σ v : A, Fin (n v)) → α) :
    List.ofFn (f ∘ numberSigma a n) =
      (List.ofFn a).flatMap (fun x => List.ofFn fun j => f ⟨x,j⟩) := by
  have h : List.ofFn (numberSigma a n) = DLP.Net.listSigma a n := by
    apply List.ext_getElem
    · simp only [List.length_ofFn]
      exact Fintype.card_congr
        ((DLP.Net.listSigma_nodup a n).getEquivOfForallMemList _ (DLP.Net.listSigma_complete a n)).symm
        |>.trans (Fintype.card_fin _)
    · intros
      rw [List.getElem_ofFn]
      rfl
  change List.ofFn (f ∘ numberSigma a n) = _
  rw [← List.map_ofFn, h]
  simp only [DLP.Net.listSigma, List.map_flatMap, ← List.ofFn_eq_map, List.map_ofFn]
  rfl

private theorem truthTable_poly {α : Type} [Enc α] (d : ℕ) (f : α → (Fin d → Bool) → Bool)
    (h : PolyT (fun p : α × List Bool => f p.1 (fun i => p.2.getD i.val false))) :
    PolyT (fun x => DLP.Net.truthTable (f x)) := by
  let words := (List.finRange (2 ^ d)).map (fun i => List.ofFn ((wordEquiv d).symm i))
  have hfilter : PolyT (fun x : α => words.filter (fun w => f x (fun i => w.getD i.val false))) :=
    PolyT.filter h (PolyT.const words)
  have hp : PolyT (fun x => Sum.inr (Sum.inl (words.filter
      (fun w => f x (fun i => w.getD i.val false)))) : α → TensorCode) := by fun_prop
  apply hp.congr
  intro x
  unfold DLP.Net.truthTable
  simp only [words, List.filter_map]
  congr 3
  apply List.filter_congr
  intro j _
  change f x _ = f x _
  congr 1
  funext i
  have hi : i.val < (List.ofFn ((wordEquiv d).symm j)).length := by simp
  simp [List.getD_eq_getElem _ _ hi]

private def cmpStepCode (c : Bool) : TensorCode :=
  DLP.Net.truthTable (fun (z : Fin 3 → Bool) =>
    decide (z 2 = borrowStep (z 0) c (z 1)))

@[fun_prop] private theorem cmpStepCode_poly : PolyT cmpStepCode := by
  apply truthTable_poly
  unfold borrowStep
  fun_prop

private def pinCode (acceptFalse acceptTrue : Bool) : TensorCode :=
  DLP.Net.truthTable (fun (z : Fin 1 → Bool) => if z 0 then acceptTrue else acceptFalse)

@[fun_prop] private theorem pinCode_poly : PolyT (fun x : Bool × Bool => pinCode x.1 x.2) := by
  apply truthTable_poly
  fun_prop

private theorem publicWord_bit (w L : ℕ) (i : Fin w) :
    publicWord w L i = L.testBit i.val := by
  rw [publicWord, ← testBit_bitsOf ((wordEquiv w).symm _) i, bitsOf_word]
  simp [Nat.testBit_mod_two_pow, i.isLt]

/-- The raw records contain the factor code and its wires, in local tensor order. -/
abbrev RawRow := TensorCode × List ℕ

private def externalWire (ext : List ℕ) (w word i : ℕ) : ℕ := ext.getD (i + w * word) 0

private def borrowWire (edgeCount w c i : ℕ) : ℕ := edgeCount + (i + (w + 1) * c)

private def compareRows (q : List Unit) (graph : DLP.Net.MultiplierGraphCode) (L : ℕ) (lt : Bool)
    (word family : ℕ) : List RawRow :=
  let w := q.length
  let e := graph.2.1.length
  (List.range w).map (fun i => (cmpStepCode (L.testBit i),
    [externalWire graph.2.2 w word i, borrowWire e w family i, borrowWire e w family (i+1)])) ++
    [(pinCode true false, [borrowWire e w family 0]),
      (pinCode (if L < 2^w then !lt else lt) lt, [borrowWire e w family w])]

@[fun_prop] private theorem externalWire_poly :
    PolyT (fun x : List ℕ × ℕ × ℕ × ℕ => externalWire x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold externalWire
  fun_prop

@[fun_prop] private theorem borrowWire_poly :
    PolyT (fun x : ℕ × ℕ × ℕ × ℕ => borrowWire x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold borrowWire
  fun_prop

@[fun_prop] private theorem compareRows_poly :
    PolyT (fun x : List Unit × DLP.Net.MultiplierGraphCode × ℕ × Bool × ℕ × ℕ =>
      compareRows x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  have hr : PolyT (fun x : List Unit × DLP.Net.MultiplierGraphCode × ℕ × Bool × ℕ × ℕ =>
      List.range x.1.length) := PolyT.range (Unary.of_length (by fun_prop))
  have hpow : PolyT (fun x : List Unit × DLP.Net.MultiplierGraphCode × ℕ × Bool × ℕ × ℕ =>
      2^x.1.length) := PolyT.two_pow (Unary.of_length (by fun_prop))
  unfold compareRows
  dsimp only
  refine PolyT.append (PolyT.map (by fun_prop) hr) ?_
  have ht : PolyT (fun x : List Unit × DLP.Net.MultiplierGraphCode × ℕ × Bool × ℕ × ℕ =>
      decide (x.2.2.1 < 2^x.1.length)) := by fun_prop
  fun_prop

private def weightRows (q : List Unit) (ext : List ℕ) (word : ℕ) (base : List ℕ) : List RawRow :=
  (List.range q.length).map fun i =>
    (.inr (.inr (base, (q.take i))), [externalWire ext q.length word i])

@[fun_prop] private theorem weightRows_poly :
    PolyT (fun x : List Unit × List ℕ × ℕ × List ℕ => weightRows x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hr : PolyT (fun x : List Unit × List ℕ × ℕ × List ℕ => List.range x.1.length) :=
    PolyT.range (Unary.of_length (by fun_prop))
  unfold weightRows
  fun_prop

abbrev AssemblyData := List Unit × DLP.Net.MultiplierGraphCode × ℕ × ℕ × ℕ × List ℕ × List ℕ

def rawRows (x : AssemblyData) : List RawRow :=
  let (q, graph, lower, upper, limit, target, inverse) := x
  let w := q.length
  let ext := graph.2.2
  let mult := (List.range graph.1.length).map (fun i => (.inl i, graph.1.getD i []))
  let pin := (List.range w).map fun i => (pinCode true false, [externalWire ext w 3 i])
  let checks := compareRows q graph lower false 0 0 ++
    (compareRows q graph upper true 0 1 ++ compareRows q graph limit true 1 2)
  ((mult ++ pin) ++ checks) ++ (weightRows q ext 1 target ++ weightRows q ext 2 inverse)

@[fun_prop] theorem rawRows_poly : PolyT rawRows := by
  have hr : PolyT (fun x : AssemblyData => List.range x.1.length) :=
    PolyT.range (Unary.of_length (by fun_prop))
  have hm : PolyT (fun x : AssemblyData => List.range x.2.1.1.length) :=
    PolyT.range (Unary.of_length (by fun_prop))
  unfold rawRows
  dsimp only
  fun_prop

def rawEdges (q : List Unit) (graph : DLP.Net.MultiplierGraphCode) : List ℕ :=
  (List.range graph.2.1.length) ++
    (List.range 3).flatMap fun c =>
      (List.range (q.length + 1)).map (borrowWire graph.2.1.length q.length c)

@[fun_prop] theorem rawEdges_poly :
    PolyT (fun x : List Unit × DLP.Net.MultiplierGraphCode => rawEdges x.1 x.2) := by
  have hm : PolyT (fun x : List Unit × DLP.Net.MultiplierGraphCode => List.range x.2.2.1.length) :=
    PolyT.range (Unary.of_length (by fun_prop))
  have hr : PolyT (fun x : (List Unit × DLP.Net.MultiplierGraphCode) × ℕ =>
      List.range (x.1.1.length + 1)) :=
    PolyT.range ((Unary.of_length (by fun_prop)).add (Unary.const 1))
  unfold rawEdges
  fun_prop

def rangeOf {α : Type} (xs : List α) : List ℕ := List.range xs.length

@[fun_prop] theorem rangeOf_poly {α : Type} [Enc α] : PolyT (rangeOf (α := α)) :=
  PolyT.range (Unary.of_length (by fun_prop))

def indicesBelow {α : Type} (xs : List α) (count : ℕ) : List ℕ := List.range (min xs.length count)

@[fun_prop] theorem indicesBelow_poly {α : Type} [Enc α] :
    PolyT (fun x : List α × ℕ => indicesBelow x.1 x.2) := by
  apply PolyT.range
  exact (Unary.of_length (w := fun x : List α × ℕ => x.1) (by fun_prop)).of_le
    (by unfold min; fun_prop) (fun _ => min_le_left ..)

def occurrences (rows : List RawRow) (wire : ℕ) : List (ℕ × ℕ) :=
  (rangeOf rows).flatMap fun v =>
    let ports := (rows.getD v (.inl 0, [])).2
    ((rangeOf ports).filter fun j => ports.getD j 0 == wire).map (v, ·)

@[fun_prop] theorem occurrences_poly :
    PolyT (fun x : List RawRow × ℕ => occurrences x.1 x.2) := by
  unfold occurrences
  fun_prop

def portNumber (wire copy : ℕ) (side : Bool) : ℕ :=
  Nat.pair (Nat.pair wire copy) side.toNat

@[fun_prop] theorem portNumber_poly :
    PolyT (fun x : ℕ × ℕ × Bool => portNumber x.1 x.2.1 x.2.2) := by
  unfold portNumber Nat.pair
  fun_prop

abbrev ClosedRow := TensorCode × List (ℕ × Bool)

def oldRows (rows : List RawRow) : List ClosedRow :=
  (rangeOf rows).map fun v =>
    let row := rows.getD v (.inl 0, [])
    (row.1, (rangeOf row.2).map fun j =>
      let e := row.2.getD j 0
      let os := occurrences rows e
      (portNumber e (os.length - 1 + os.idxOf (v,j)) true, false))

@[fun_prop] theorem oldRows_poly : PolyT oldRows := by
  unfold oldRows
  fun_prop

def forks (rows : List RawRow) (edges : List ℕ) : List ClosedRow :=
  edges.flatMap fun e =>
    (indicesBelow (occurrences rows e) ((occurrences rows e).length - 1)).map fun j =>
      (.inr (.inl [[false,false,false],[true,true,true]]),
        [(portNumber e j true, false), (portNumber e (2*j+1) false, false),
          (portNumber e (2*j+2) false, false)])

@[fun_prop] theorem forks_poly : PolyT (fun x : List RawRow × List ℕ => forks x.1 x.2) := by
  unfold forks
  fun_prop

def caps (rows : List RawRow) (edges : List ℕ) : List ClosedRow :=
  edges.flatMap fun e =>
    let first : ClosedRow := (.inr (.inl [[false],[true]]), [(portNumber e 0 false, false)])
    if (occurrences rows e).isEmpty then
      [first, (.inr (.inl [[false],[true]]), [(portNumber e 0 true, false)])]
    else [first]

@[fun_prop] theorem caps_poly : PolyT (fun x : List RawRow × List ℕ => caps x.1 x.2) := by
  unfold caps
  fun_prop

def copies (rows : List RawRow) (edges : List ℕ) : List (ℕ × ℕ) :=
  edges.flatMap fun e =>
    (List.range (1 + 2 * ((occurrences rows e).length - 1))).map (e, ·)

@[fun_prop] theorem copies_poly : PolyT (fun x : List RawRow × List ℕ => copies x.1 x.2) := by
  have hr : PolyT (fun x : (List RawRow × List ℕ) × ℕ =>
      List.range (1 + 2 * ((occurrences x.1.1 x.2).length - 1))) := by
    apply PolyT.range
    apply Unary.add (Unary.const 1)
    apply Unary.mul (Unary.const 2)
    exact (Unary.of_length (w := fun x : (List RawRow × List ℕ) × ℕ => occurrences x.1.1 x.2)
      (by fun_prop)).of_le (by fun_prop) (fun _ => Nat.sub_le ..)
  unfold copies
  fun_prop

def expanded (rows : List RawRow) (edges : List ℕ) : List ClosedRow × List ℕ :=
  let cs := copies rows edges
  let tail : List ClosedRow := cs.map fun (e,j) =>
    (.inr (.inl [[false,false],[true,true]]),
      [(portNumber e j false, true), (portNumber e j true, true)])
  ((oldRows rows ++ (forks rows edges ++ caps rows edges)) ++ tail,
    cs.flatMap fun (e,j) => [portNumber e j false, portNumber e j true])

@[fun_prop] theorem expanded_poly : PolyT (fun x : List RawRow × List ℕ => expanded x.1 x.2) := by
  unfold expanded
  fun_prop

private theorem numberBool_rows {α : Type} (f : Bool → α) :
    List.ofFn (fun i => f (numberBool i)) = [f false, f true] := by
  change List.ofFn (n := 2) (fun i => f (finTwoEquiv i)) = _
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  rfl

private theorem numberSum_enum {A B : Type} [Fintype A] [Fintype B]
    (a : Fin (Fintype.card A) ≃ A) (b : Fin (Fintype.card B) ≃ B) :
    List.ofFn (numberSum a b) = (List.ofFn a).map Sum.inl ++ (List.ofFn b).map Sum.inr := by
  simpa only [List.map_ofFn, Function.comp_def] using numberSum_rows a b (fun x => x)

private theorem numberFin_enum (n : ℕ) : List.ofFn (numberFin n) = List.finRange n := by
  change _ = List.ofFn (fun i : Fin n => i)
  exact numberFin_rows n (fun x => x)

private theorem numberBool_enum : List.ofFn numberBool = [false,true] :=
  numberBool_rows (fun x => x)

private theorem numberProd_enum {A B : Type} [Fintype A] [Fintype B]
    (a : Fin (Fintype.card A) ≃ A) (b : Fin (Fintype.card B) ≃ B) :
    List.ofFn (numberProd a b) = (List.ofFn a).flatMap (fun x => (List.ofFn b).map (x, ·)) := by
  simpa only [List.map_ofFn, Function.comp_def] using numberProd_rows a b (fun x => x)

private theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_ofFn]

private theorem take_unit (q : List Unit) (n : ℕ) (h : n ≤ q.length) :
    q.take n = List.replicate n () := by
  have hq : q = List.replicate q.length () := List.eq_replicate_of_mem fun a _ => Subsingleton.elim a ()
  calc
    _ = (List.replicate q.length ()).take n := congrArg (List.take n) hq
    _ = _ := by rw [List.take_replicate, Nat.min_eq_left h]

private def wireId {w : ℕ} (P : ParsimoniousMultiplier w) : AssemblyEdge P → ℕ
  | .inl e => e.val
  | .inr (c,i) => borrowWire P.G.nE w c.val i.val

private theorem wireId_injective {w : ℕ} (P : ParsimoniousMultiplier w) :
    Function.Injective (wireId P) := by
  rintro (e | ⟨c,i⟩) (e' | ⟨c',i'⟩) h
  · exact congrArg Sum.inl (Fin.ext h)
  · have hl := e.isLt
    simp only [wireId, borrowWire] at h
    omega
  · have hl := e'.isLt
    simp only [wireId, borrowWire] at h
    omega
  · simp only [wireId] at h
    have he : (finProdFinEquiv (c,i)).val = (finProdFinEquiv (c',i')).val := by
      change i.val + (w+1)*c.val = i'.val + (w+1)*c'.val
      exact Nat.add_left_cancel h
    exact congrArg Sum.inr (finProdFinEquiv.injective (Fin.ext he))

private theorem extWire_eq (q : List Unit) (word : Fin 4) (i : Fin q.length) :
    externalWire (lzrGraphCode q).2.2 q.length word.val i.val =
      ((lzrMultiplier q.length).ext (multiplierBit word i)).val := by
  rw [lzrGraphCode_eq]
  unfold externalWire
  have hi := (multiplierBit word i).isLt
  change i.val + q.length * word.val < 4 * q.length at hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  rfl

private def rowCode {E : Type} (R : NetGraph E) (id : E → ℕ)
    (code : R.Vertex → TensorCode) (v : R.Vertex) : RawRow :=
  (code v, List.ofFn fun j => id (R.label ⟨v,j⟩))

private theorem compareRows_eq (q : List Unit) (L : ℕ) (lt : Bool) (word : Fin 4) (c : Fin 3) :
    compareRows q (lzrGraphCode q) L lt word.val c.val =
      List.ofFn (rowCode (wiredCmp (lzrMultiplier q.length) word c L lt)
        (wireId (lzrMultiplier q.length)) (DLP.Net.borrowCode q.length L lt) ∘
        numberSum (numberFin q.length) numberBool) := by
  rw [← List.map_ofFn]
  simp only [numberSum_enum, numberFin_enum, numberBool_enum, List.map_append, List.map_map,
    ← List.ofFn_eq_map, List.map_cons, List.map_nil, Function.comp_apply]
  unfold compareRows
  dsimp only
  congr 1
  · rw [range_map_fin, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    have hE : (lzrGraphCode q).2.1.length = (lzrMultiplier q.length).G.nE := by
      rw [lzrGraphCode_eq, List.length_ofFn]
    simp only [Function.comp_apply, rowCode, DLP.Net.borrowCode, cmpStepCode, publicWord_bit, hE]
    rw [extWire_eq q word i]
    rfl
  · have hE : (lzrGraphCode q).2.1.length = (lzrMultiplier q.length).G.nE := by
      rw [lzrGraphCode_eq, List.length_ofFn]
    simp only [rowCode, DLP.Net.borrowCode, hE]
    congr 2
    apply Prod.ext
    · dsimp only
      unfold pinCode
      apply congrArg (DLP.Net.truthTable (d := 1))
      funext z
      by_cases h : L < 2 ^ q.length <;> cases lt <;> cases hz : z 0 <;> simp [h,hz]
    · rfl

theorem rawEdges_eq (q : List Unit) :
    rawEdges q (lzrGraphCode q) =
      List.ofFn (wireId (lzrMultiplier q.length) ∘ rawAssemblyEdges (lzrMultiplier q.length)) := by
  unfold rawEdges rawAssemblyEdges
  rw [← List.map_ofFn]
  simp only [numberSum_enum, numberFin_enum, numberProd_enum, List.map_append, List.map_map,
    List.map_flatMap, Function.comp_apply]
  rw [show (lzrGraphCode q).2.1.length = (lzrMultiplier q.length).G.nE by
    rw [lzrGraphCode_eq, List.length_ofFn]]
  congr 1
  · simpa [wireId, Function.comp_def] using (finRange_val (lzrMultiplier q.length).G.nE).symm
  · rw [← finRange_val 3, List.flatMap_map]
    apply List.flatMap_congr
    intro c _
    rw [← finRange_val (q.length + 1), List.map_map]
    rfl

private theorem rawRows_eq (q : List Unit) (l u m : ℕ) (F : FieldCode) (R : ℕ)
    (a h : List ℕ) :
    let P := lzrMultiplier q.length
    let T := rawAssembly P l u m (packedOn F R h) (packedOn F R a)
    let C := rawAssemblyCode P l u m F R h a
    rawRows (q, lzrGraphCode q, l, u, m, h, a) =
      List.ofFn (rowCode T (wireId P) C ∘
        rawAssemblyVertices P l u m (packedOn F R h) (packedOn F R a)) := by
  dsimp only
  let P := lzrMultiplier q.length
  let T := rawAssembly P l u m (packedOn F R h) (packedOn F R a)
  let f := rowCode T (wireId P) (rawAssemblyCode P l u m F R h a)
  let word := numberFin q.length
  let cmp := numberSum word numberBool
  let mult := numberFin P.G.nV
  change _ = List.ofFn (f ∘ numberSum
    (numberSum (numberSum mult word) (numberSum cmp (numberSum cmp cmp))) (numberSum word word))
  rw [numberSum_rows_comp _ _ f,
    numberSum_rows _ _ (fun v => f (.inl v)),
    numberSum_rows _ _ (fun v => f (.inl (.inl v))),
    numberSum_rows _ _ (fun v => f (.inl (.inr v))),
    numberSum_rows _ _ (fun v => f (.inl (.inr (.inr v)))),
    numberSum_rows _ _ (fun v => f (.inr v))]
  dsimp only [word,mult]
  rw [numberFin_rows P.G.nV (fun v => f (.inl (.inl (.inl v)))),
    numberFin_rows q.length (fun v => f (.inl (.inl (.inr v)))),
    numberFin_rows q.length (fun v => f (.inr (.inl v))),
    numberFin_rows q.length (fun v => f (.inr (.inr v)))]
  unfold rawRows
  dsimp only
  congr 1
  · congr 1
    · congr 1
      · rw [show (lzrGraphCode q).1.length = (lzrMultiplier q.length).G.nV by
            rw [lzrGraphCode_eq, List.length_ofFn],
          range_map_fin]
        apply congrArg List.ofFn
        funext i
        simp only [f, rowCode]
        congr 1
        rw [lzrGraphCode_eq, getD_ofFn]
        exact (List.ofFn_getElem_eq_map (P.G.ports i) Fin.val).symm
      · rw [range_map_fin]
        apply congrArg List.ofFn
        funext i
        rw [show externalWire (lzrGraphCode q).2.2 q.length 3 i.val = _ from extWire_eq q 3 i]
        rfl
    · have h₁ := compareRows_eq q l false 0 0
      have h₂ := compareRows_eq q u true 0 1
      have h₃ := compareRows_eq q m true 1 2
      change compareRows q (lzrGraphCode q) l false 0 0 ++
        (compareRows q (lzrGraphCode q) u true 0 1 ++ compareRows q (lzrGraphCode q) m true 1 2) = _
      rw [show compareRows q (lzrGraphCode q) l false 0 0 = _ from h₁,
        show compareRows q (lzrGraphCode q) u true 0 1 = _ from h₂,
        show compareRows q (lzrGraphCode q) m true 1 2 = _ from h₃]
      rfl
  · have hw (word : Fin 4) (base : List ℕ) :
        weightRows q (lzrGraphCode q).2.2 word.val base =
          List.ofFn (fun i : Fin q.length =>
            (.inr (.inr (base, List.replicate i.val ())),
              [(lzrMultiplier q.length).ext (multiplierBit word i) |>.val])) := by
      unfold weightRows
      rw [range_map_fin]
      apply congrArg List.ofFn
      funext i
      rw [extWire_eq q word i]
      rw [take_unit _ _ i.isLt.le]
    rw [show weightRows q (lzrGraphCode q).2.2 1 h = _ from hw 1 h,
      show weightRows q (lzrGraphCode q).2.2 2 a = _ from hw 2 a]
    rfl

section Expansion

variable {E : Type} [Fintype E] [DecidableEq E]
    (T : NetGraph E) (a : Fin T.V ≃ T.Vertex) (e : Fin (Fintype.card E) ≃ E)
    (id : E → ℕ) (hi : Function.Injective id) (code : T.Vertex → TensorCode)

private def occOrder : T.OccurrenceOrder :=
  letI : DecidableEq T.Vertex := a.symm.injective.decidableEq
  T.orderedOccurrences a

private def position (p : T.Port) : ℕ × ℕ := ((a.symm p.1).val, p.2.val)

private theorem position_injective : Function.Injective (position T a) := by
  rintro ⟨v,j⟩ ⟨u,k⟩ h
  have he : v = u := a.symm.injective (Fin.ext (congrArg Prod.fst h))
  subst u
  have hj : j = k := Fin.ext (congrArg Prod.snd h)
  subst k
  rfl

include hi in
private theorem occurrences_eq (w : E) :
    occurrences (List.ofFn (rowCode T id code ∘ a)) (id w) =
      ((DLP.Net.listSigma a T.arity).filter (fun p => decide (T.label p = w))).map (position T a) := by
  unfold occurrences rangeOf
  simp only [List.length_ofFn]
  rw [← finRange_val T.V, List.flatMap_map]
  simp only [DLP.Net.listSigma, List.filter_flatMap, List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [getD_ofFn]
  simp only [Function.comp_apply, rowCode, List.length_ofFn]
  rw [← finRange_val (T.arity (a i))]
  simp only [List.filter_map, List.map_map]
  simp only [Function.comp_def, position, Equiv.symm_apply_apply, getD_ofFn]
  congr 1
  apply List.filter_congr
  intro j _
  by_cases h : T.label ⟨a i,j⟩ = w
  · simp [h]
  · simp [h, show id (T.label ⟨a i,j⟩) ≠ id w from fun he => h (hi he)]

theorem idxOf_map_injective {A B : Type} [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
    (f : A → B) (hf : Function.Injective f) (xs : List A) (x : A) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    classical
    by_cases h : y = x
    · simp [h, List.idxOf_cons, ih]
    · simp [List.idxOf_cons, ih, h, show f y ≠ f x from fun he => h (hf he)]

include hi in
private theorem occurrence_length (w : E) :
    (occurrences (List.ofFn (rowCode T id code ∘ a)) (id w)).length = T.fanout w := by
  rw [occurrences_eq T a id hi code w, List.length_map, fanout]
  let os := (DLP.Net.listSigma a T.arity).filter fun p => decide (T.label p = w)
  have h (p : T.Port) : p ∈ os ↔ T.label p = w := by
    simp [os, DLP.Net.listSigma_complete a T.arity p]
  let x := Equiv.subtypeEquivRight (fun p => (h p).symm)
  letI : DecidableEq T.Vertex := a.symm.injective.decidableEq
  let y := ((DLP.Net.listSigma_nodup a T.arity).filter _).getEquiv os
  simpa using Fintype.card_congr (y.trans x.symm)

include hi in
private theorem occurrence_index (p : T.Port) :
    (occurrences (List.ofFn (rowCode T id code ∘ a)) (id (T.label p))).idxOf (position T a p) =
      (occOrder T a (T.label p) ⟨p,rfl⟩).val := by
  letI : DecidableEq T.Vertex := a.symm.injective.decidableEq
  rw [occurrences_eq T a id hi code, idxOf_map_injective _ (position_injective T a)]
  rfl

private def expandedId (x : T.CopyEdge × Bool) : ℕ :=
  portNumber (id x.1.1) x.1.2.val x.2

include hi in
private theorem expandedId_injective : Function.Injective (expandedId T id) := by
  rintro ⟨⟨w,i⟩,b⟩ ⟨⟨w',j⟩,b'⟩ h
  simp only [expandedId, portNumber, Nat.pair_eq_pair] at h
  obtain ⟨⟨hw,hj⟩,hb⟩ := h
  obtain rfl := hi hw
  obtain rfl := Fin.ext hj
  cases b <;> cases b' <;> simp_all

@[reducible] private def expandedGraph : NetGraph (T.CopyEdge × Bool) :=
  (T.split (occOrder T a)).subdivide (T.split_closed (occOrder T a))

private def expandedOrder : (expandedGraph T a).PortOrdering :=
  let o := occOrder T a
  let H := T.split o
  let hc := T.split_closed o
  let cs := numberSigma e (fun w => 1 + 2 * (T.fanout w - 1))
  let fs := numberSigma e (fun w => T.fanout w - 1)
  let caps := numberSigma e (fun w => 1 + if T.fanout w = 0 then 1 else 0)
  PortOrdering.ofClosed ⟨fun p => H.subdivideSide hc p.1, H.subdivide_twoEnds hc⟩
    (numberSum (numberSum a (numberSum fs caps)) cs) (numberProd cs numberBool)

private def expandedCode : (expandedGraph T a).Vertex → TensorCode :=
  DLP.Net.subdivideCode (DLP.Net.splitCode code)

private def closedRowCode (v : (expandedGraph T a).Vertex) : ClosedRow :=
  let L := expandedOrder T a e
  (expandedCode T a code v, List.ofFn fun j =>
    let p := L.ends.symm ⟨v,j⟩
    (expandedId T id p.1, p.2))

include hi in
private theorem oldRows_eq :
    oldRows (List.ofFn (rowCode T id code ∘ a)) =
      List.ofFn (fun i => closedRowCode T a e id code (.inl (.inl (a i)))) := by
  unfold oldRows rangeOf
  rw [List.length_ofFn, range_map_fin]
  apply congrArg List.ofFn
  funext i
  rw [getD_ofFn]
  simp only [Function.comp_apply, rowCode, List.length_ofFn, range_map_fin]
  congr 1
  apply congrArg List.ofFn
  funext j
  rw [getD_ofFn]
  rw [occurrence_length T a id hi code]
  have hx := occurrence_index T a id hi code (⟨a i,j⟩ : T.Port)
  simp only [position, Equiv.symm_apply_apply] at hx
  rw [hx]
  rfl

include hi in
private theorem copies_eq :
    copies (List.ofFn (rowCode T id code ∘ a)) (List.ofFn (id ∘ e)) =
      List.ofFn ((fun s : T.CopyEdge => (id s.1,s.2.val)) ∘
        numberSigma e (fun w => 1 + 2 * (T.fanout w - 1))) := by
  unfold copies
  rw [numberSigma_rows e _ (fun s : T.CopyEdge => (id s.1,s.2.val)),
    ← List.map_ofFn (g := id) (f := e), List.flatMap_map]
  apply List.flatMap_congr
  intro w _
  rw [occurrence_length T a id hi code, range_map_fin]

include hi in
private theorem forks_eq :
    forks (List.ofFn (rowCode T id code ∘ a)) (List.ofFn (id ∘ e)) =
      List.ofFn ((fun s : T.Fork => closedRowCode T a e id code (.inl (.inr (.inl s)))) ∘
        numberSigma e (fun w => T.fanout w - 1)) := by
  unfold forks indicesBelow
  rw [numberSigma_rows e _ (fun s : T.Fork => closedRowCode T a e id code (.inl (.inr (.inl s)))),
    ← List.map_ofFn (g := id) (f := e), List.flatMap_map]
  apply List.flatMap_congr
  intro w _
  rw [occurrence_length T a id hi code, Nat.min_eq_right (Nat.sub_le ..), range_map_fin]
  rfl

include hi in
private theorem caps_eq :
    caps (List.ofFn (rowCode T id code ∘ a)) (List.ofFn (id ∘ e)) =
      List.ofFn ((fun s : T.Cap => closedRowCode T a e id code (.inl (.inr (.inr s)))) ∘
        numberSigma e (fun w => 1 + if T.fanout w = 0 then 1 else 0)) := by
  unfold caps
  rw [numberSigma_rows e _ (fun s : T.Cap => closedRowCode T a e id code (.inl (.inr (.inr s)))),
    ← List.map_ofFn (g := id) (f := e), List.flatMap_map]
  apply List.flatMap_congr
  intro w _
  have h : (occurrences (List.ofFn (rowCode T id code ∘ a)) (id w)).isEmpty =
      decide (T.fanout w = 0) := by
    rw [← occurrence_length T a id hi code w]
    cases occurrences (List.ofFn (rowCode T id code ∘ a)) (id w) <;> rfl
  rw [h]
  by_cases hw : T.fanout w = 0 <;> simp only [hw, decide_true, decide_false, ↓reduceIte] <;> rfl

include hi in
private theorem expanded_eq :
    expanded (List.ofFn (rowCode T id code ∘ a)) (List.ofFn (id ∘ e)) =
      (List.ofFn (closedRowCode T a e id code ∘ (expandedOrder T a e).vertices),
        (expandedOrder T a e).edgeList.map (expandedId T id)) := by
  unfold expanded
  dsimp only
  rw [oldRows_eq T a e id hi code, forks_eq T a e id hi code, caps_eq T a e id hi code,
    copies_eq T a e id hi code]
  apply Prod.ext
  · let f := closedRowCode T a e id code
    let cs := numberSigma e (fun w => 1 + 2 * (T.fanout w - 1))
    let fs := numberSigma e (fun w => T.fanout w - 1)
    let caps := numberSigma e (fun w => 1 + if T.fanout w = 0 then 1 else 0)
    change _ = List.ofFn (f ∘ numberSum (numberSum a (numberSum fs caps)) cs)
    rw [numberSum_rows_comp _ _ f, numberSum_rows _ _ (fun v => f (.inl v)),
      numberSum_rows _ _ (fun v => f (.inl (.inr v)))]
    rw [List.map_ofFn]
    rfl
  · change _ = ((List.finRange _).map (numberProd _ numberBool)).map _
    rw [List.map_map, ← List.ofFn_eq_map]
    let cs := numberSigma e (fun w => 1 + 2 * (T.fanout w - 1))
    have hp : List.ofFn (expandedId T id ∘ numberProd cs numberBool) =
        (List.ofFn cs).flatMap (fun w => List.ofFn fun j => expandedId T id (w,numberBool j)) :=
      numberProd_rows cs numberBool (expandedId T id)
    rw [hp, ← List.map_ofFn (g := fun s : T.CopyEdge => (id s.1,s.2.val)), List.flatMap_map]
    apply List.flatMap_congr
    intro w _
    exact (numberBool_rows (fun b => expandedId T id (w,b))).symm

end Expansion

/-- Edge labels are natural numbers, but the order of the labels and every
port's choice of end are those of the upstream assembly. -/
abbrev LzrEdge (w l u m : ℕ) (F : FieldCode) (R : ℕ) (h ai : List ℕ) :=
  (rawAssembly (lzrMultiplier w) l u m (packedOn F R h) (packedOn F R ai)).CopyEdge × Bool

def lzrEdgeId (w l u m : ℕ) (F : FieldCode) (R : ℕ) (h ai : List ℕ) :
    LzrEdge w l u m F R h ai → ℕ :=
  let P := lzrMultiplier w
  expandedId (rawAssembly P l u m (packedOn F R h) (packedOn F R ai)) (wireId P)

theorem lzrEdgeId_injective (w l u m : ℕ) (F : FieldCode) (R : ℕ) (h ai : List ℕ) :
    Function.Injective (lzrEdgeId w l u m F R h ai) :=
  expandedId_injective _ _ (wireId_injective _)

theorem expanded_lzr_eq (q : List Unit) (l u m : ℕ) (F : FieldCode) (R : ℕ) (h ai : List ℕ) :
    let P := lzrMultiplier q.length
    let G := weightedAssembly P l u m F R h ai
    let L := assemblePortOrdering P l u m (packedOn F R h) (packedOn F R ai)
    let C := weightedAssemblyCode P l u m F R h ai
    let id := lzrEdgeId q.length l u m F R h ai
    expanded (rawRows (q,lzrGraphCode q,l,u,m,h,ai)) (rawEdges q (lzrGraphCode q)) =
      (List.ofFn (fun i =>
        let v := L.vertices i
        (C v, List.ofFn fun j => let p := L.ends.symm (⟨v,j⟩ : G.Port); (id p.1,p.2))),
        L.edgeList.map id) := by
  dsimp only
  rw [rawRows_eq q l u m F R ai h, rawEdges_eq]
  exact expanded_eq _ _ _ _ (wireId_injective _) _

end DLP.Frontend
