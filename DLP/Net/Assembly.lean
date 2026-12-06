module

public import DLP.Net.Borrow
public import DLP.Net.Equality
public import DLP.Net.Numbering

@[expose] public section

namespace DLP.Net
open NetGraph

variable {w : ℕ}

abbrev AssemblyEdge (m : ParsimoniousMultiplier w) :=
  Fin m.G.nE ⊕ (Fin 3 × Fin (w + 1))

def multiplierBit (q : Fin 4) (i : Fin w) : Fin (4 * w) :=
  finProdFinEquiv (q, i)

def readWord (a : Fin (4 * w) → Bool) (q : Fin 4) : Fin w → Bool :=
  fun i => a (multiplierBit q i)

def boundaryWord (x : Fin 4 → Fin w → Bool) : Fin (4 * w) → Bool :=
  fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp] theorem read_boundaryWord (x : Fin 4 → Fin w → Bool) (q : Fin 4) :
    readWord (boundaryWord x) q = x q := by
  funext i
  simp [readWord, boundaryWord, multiplierBit]

private theorem boundary_ext {a b : Fin (4 * w) → Bool}
    (h : ∀ q, readWord a q = readWord b q) : a = b := by
  funext i
  obtain ⟨⟨q, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact congrFun (h q) j

theorem mulRelB_iff (a : Fin (4 * w) → Bool) :
    mulRelB w a = true ↔ bitsOf (readWord a 0) * bitsOf (readWord a 1) =
      bitsOf (readWord a 2) + 2 ^ w * bitsOf (readWord a 3) := by
  unfold mulRelB
  rw [beq_iff_eq]
  have hs (q : Fin 4) (off : ℕ) (ho : off ≤ 3 * w) (he : off = w * q.val) :
      sliceOf w off ho a = readWord a q := by
    funext i
    apply congrArg a
    apply Fin.ext
    change off + i.val = i.val + w * q.val
    rw [he, Nat.add_comm]
  have h₀ := hs 0 0 (by omega) (by change 0 = w * 0; simp)
  have h₁ := hs 1 w (by omega) (by change w = w * 1; simp)
  have h₂ := hs 2 (2 * w) (by omega) (by change 2 * w = w * 2; exact Nat.mul_comm ..)
  have h₃ := hs 3 (3 * w) (by omega) (by change 3 * w = w * 3; exact Nat.mul_comm ..)
  rw [h₀, h₁, h₂, h₃]

@[reducible] def multiplierFactors (m : ParsimoniousMultiplier w) : NetGraph (Fin m.G.nE) where
  Vertex := Fin m.G.nV
  arity := m.G.deg
  port v j := (m.G.ports v).get j
  tensor v x := ind (m.T v x = true)

/-- A family of unary tensors, one per indexed bit. -/
@[reducible] def unaryFactors {E : Type} (loc : Fin w → E) (f : Fin w → Bool → ℤ) :
    NetGraph E where
  Vertex := Fin w
  arity _ := 1
  port i _ := loc i
  tensor i x := f i (x 0)

/-- Each on entry is the evaluation of the canonical lift of a field power.
The caller supplies the canonical lift, since only the integer tables enter
the network. -/
def packedTable {K : Type} [Monoid K] (R : ℤ) (lift : K → Polynomial ℤ)
    (g : K) : ℕ → ℤ :=
  fun k => (lift (g ^ (2 ^ k))).eval R

def bitWeight (on : ℤ) (x : Bool) : ℤ := if x then on else 1

def wordWeight (on : ℕ → ℤ) (x : Fin w → Bool) : ℤ :=
  ∏ i : Fin w, bitWeight (on i.val) (x i)

def rawBit (m : ParsimoniousMultiplier w) (q : Fin 4) (i : Fin w) : AssemblyEdge m :=
  .inl (m.ext (multiplierBit q i))

def assembledWord (m : ParsimoniousMultiplier w) (x : AssemblyEdge m → Bool)
    (q : Fin 4) : Fin w → Bool :=
  fun i => x (rawBit m q i)

def cmpWire (m : ParsimoniousMultiplier w) (q : Fin 4) (c : Fin 3) :
    Fin w ⊕ Fin (w + 1) → AssemblyEdge m :=
  Sum.elim (rawBit m q) (fun u => .inr (c, u))

@[reducible] def wiredCmp (m : ParsimoniousMultiplier w) (q : Fin 4) (c : Fin 3)
    (L : ℕ) (lt : Bool) : NetGraph (AssemblyEdge m) :=
  (borrowGraph w L lt).rename (cmpWire m q c)

@[reducible] def rawAssembly (m : ParsimoniousMultiplier w) (L₁ L₂ M : ℕ)
    (J Z : ℕ → ℤ) : NetGraph (AssemblyEdge m) :=
  let mult := (multiplierFactors m).rename Sum.inl
  let pin := unaryFactors (rawBit m 3) (fun _ x => ind (x = false))
  let checks := (wiredCmp m 0 0 L₁ false).join
    ((wiredCmp m 0 1 L₂ true).join (wiredCmp m 1 2 M true))
  let weights := (unaryFactors (rawBit m 1) (fun i => bitWeight (J i.val))).join
    (unaryFactors (rawBit m 2) (fun i => bitWeight (Z i.val)))
  ((mult.join pin).join checks).join weights

/-- Number vertices by their factor family, then by their original index. -/
def rawAssemblyVertices (m : ParsimoniousMultiplier w) (L₁ L₂ M : ℕ) (J Z : ℕ → ℤ) :
    Fin (rawAssembly m L₁ L₂ M J Z).V ≃ (rawAssembly m L₁ L₂ M J Z).Vertex :=
  let word := numberFin w
  let cmp := numberSum word numberBool
  numberSum (numberSum (numberSum (numberFin m.G.nV) word)
    (numberSum cmp (numberSum cmp cmp))) (numberSum word word)

def rawAssemblyEdges (m : ParsimoniousMultiplier w) :
    Fin (Fintype.card (AssemblyEdge m)) ≃ AssemblyEdge m :=
  numberSum (numberFin m.G.nE) (numberProd (numberFin 3) (numberFin (w + 1)))

def rawAssemblyOccurrences (m : ParsimoniousMultiplier w) (L₁ L₂ M : ℕ) (J Z : ℕ → ℤ) :
    (rawAssembly m L₁ L₂ M J Z).OccurrenceOrder :=
  let G := rawAssembly m L₁ L₂ M J Z
  let vertices := rawAssemblyVertices m L₁ L₂ M J Z
  letI : DecidableEq G.Vertex := vertices.symm.injective.decidableEq
  G.orderedOccurrences vertices

@[reducible] def MultOK (m : ParsimoniousMultiplier w) (x : Fin m.G.nE → Bool) : Prop :=
  ∀ v, m.T v (fun j => x ((m.G.ports v).get j)) = true

def Accepted (L₁ L₂ M i j : ℕ) : Prop := L₁ ≤ i ∧ i < L₂ ∧ j < M

instance (L₁ L₂ M i j : ℕ) : Decidable (Accepted L₁ L₂ M i j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def cmpInput (c : Fin 3) : Fin 4 := ![0, 0, 1] c

def cmpBound (L₁ L₂ M : ℕ) (c : Fin 3) : ℕ := ![L₁, L₂, M] c

def canonicalBorrows (L₁ L₂ M : ℕ) (a : Fin 4 → Fin w → Bool)
    (p : Fin 3 × Fin (w + 1)) : Bool :=
  borrowAt (a (cmpInput p.1)) (publicWord w (cmpBound L₁ L₂ M p.1)) p.2

@[reducible] def AssemblyOK (m : ParsimoniousMultiplier w) (L₁ L₂ M : ℕ)
    (x : AssemblyEdge m → Bool) : Prop :=
  MultOK m (x ∘ Sum.inl) ∧
    assembledWord m x 3 = (fun _ => false) ∧
    (x ∘ Sum.inr) = canonicalBorrows L₁ L₂ M (assembledWord m x) ∧
    Accepted L₁ L₂ M (bitsOf (assembledWord m x 0)) (bitsOf (assembledWord m x 1))

private theorem ind_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    ind P * ind Q = ind (P ∧ Q) := by
  by_cases h : P <;> by_cases k : Q <;> simp [ind, h, k]

private theorem wiredCmp_eval (m : ParsimoniousMultiplier w) (q : Fin 4) (c : Fin 3)
    (L : ℕ) (lt : Bool) (x : AssemblyEdge m → Bool) :
    (wiredCmp m q c L lt).eval x =
      ind ((fun k => x (.inr (c, k))) = borrowAt (assembledWord m x q) (publicWord w L) ∧
        decide (bitsOf (assembledWord m x q) < L) = lt) := by
  rw [wiredCmp, eval_rename]
  have h : x ∘ cmpWire m q c = Sum.elim (assembledWord m x q) (fun k => x (.inr (c, k))) := by
    funext p
    cases p <;> rfl
  rw [h]
  exact borrowGraph_eval lt _ _

private theorem rawAssembly_eval (m : ParsimoniousMultiplier w) (L₁ L₂ M : ℕ)
    (J Z : ℕ → ℤ) (x : AssemblyEdge m → Bool) :
    (rawAssembly m L₁ L₂ M J Z).eval x =
      (if AssemblyOK m L₁ L₂ M x then 1 else 0) *
        (wordWeight J (assembledWord m x 1) * wordWeight Z (assembledWord m x 2)) := by
  classical
  unfold rawAssembly
  simp only [eval_join]
  rw [wiredCmp_eval, wiredCmp_eval, wiredCmp_eval, eval_rename]
  have hMult : (multiplierFactors m).eval (x ∘ Sum.inl) = ind (MultOK m (x ∘ Sum.inl)) := by
    unfold MultOK
    rw [← prod_ind]
    rfl
  have hPin : (unaryFactors (rawBit m 3) (fun _ x => ind (x = false))).eval x =
      ind (assembledWord m x 3 = (fun _ => false)) := by
    change (∏ i : Fin w, ind (assembledWord m x 3 i = false)) = _
    rw [prod_ind]
    congr 1
    exact propext funext_iff.symm
  rw [hMult, hPin]
  simp only [ind_mul]
  congr 2
  apply propext
  simp only [AssemblyOK, Accepted, decide_eq_false_iff_not, Nat.not_lt, decide_eq_true_eq]
  have hbor : ((x ∘ Sum.inr) = canonicalBorrows L₁ L₂ M (assembledWord m x)) ↔
      ((fun k => x (.inr (0, k))) = borrowAt (assembledWord m x 0) (publicWord w L₁) ∧
       (fun k => x (.inr (1, k))) = borrowAt (assembledWord m x 0) (publicWord w L₂) ∧
       (fun k => x (.inr (2, k))) = borrowAt (assembledWord m x 1) (publicWord w M)) := by
    constructor
    · intro h
      exact ⟨funext (fun k => congrFun h (0, k)), funext (fun k => congrFun h (1, k)),
        funext (fun k => congrFun h (2, k))⟩
    · rintro ⟨h₁, h₂, h₃⟩
      funext p
      obtain ⟨c, k⟩ := p
      fin_cases c
      · exact congrFun h₁ k
      · exact congrFun h₂ k
      · exact congrFun h₃ k
  rw [hbor]
  tauto

/-- Pinning the high word to zero retains exactly the terms whose products fit
the low word. This formula retains that fit condition explicitly. -/
def packedZFit (w L₁ L₂ M : ℕ) (J Z : ℕ → ℤ) : ℤ :=
  ∑ p : Fin (2 ^ w) × Fin (2 ^ w),
    if Accepted L₁ L₂ M p.1.val p.2.val ∧ p.1.val * p.2.val < 2 ^ w then
      wordWeight J ((wordEquiv w).symm p.2) *
        wordWeight Z (publicWord w (p.1.val * p.2.val))
    else 0

private theorem boundary_valid (m : ParsimoniousMultiplier w) (x : AssemblyEdge m → Bool)
    (h : MultOK m (x ∘ Sum.inl)) : mulRelB w (fun i => x (.inl (m.ext i))) = true := by
  by_contra hn
  exact (m.parsimonious.2 _).2 hn ⟨x ∘ Sum.inl, fun _ => rfl, h⟩

private theorem valid_mul (m : ParsimoniousMultiplier w) (x : AssemblyEdge m → Bool)
    (h : MultOK m (x ∘ Sum.inl)) (hzero : assembledWord m x 3 = fun _ => false) :
    bitsOf (assembledWord m x 0) * bitsOf (assembledWord m x 1) =
      bitsOf (assembledWord m x 2) := by
  have hprod := (mulRelB_iff _).mp (boundary_valid m x h)
  change bitsOf (assembledWord m x 0) * bitsOf (assembledWord m x 1) =
    bitsOf (assembledWord m x 2) + 2 ^ w * bitsOf (assembledWord m x 3) at hprod
  simpa [hzero, bitsOf] using hprod

theorem rawAssembly_val (m : ParsimoniousMultiplier w) (L₁ L₂ M : ℕ)
    (J Z : ℕ → ℤ) : (rawAssembly m L₁ L₂ M J Z).val = packedZFit w L₁ L₂ M J Z := by
  classical
  let read : (AssemblyEdge m → Bool) → Fin (2 ^ w) × Fin (2 ^ w) :=
    fun x => (wordEquiv w (assembledWord m x 0), wordEquiv w (assembledWord m x 1))
  unfold val packedZFit
  apply sum_supported (AssemblyOK m L₁ L₂ M)
    (fun p => Accepted L₁ L₂ M p.1.val p.2.val ∧ p.1.val * p.2.val < 2 ^ w) _ _ read
  · intro x h
    rw [rawAssembly_eval, ite_eq_right h, zero_mul]
  · intro p h
    exact ite_eq_right h
  · intro x h
    dsimp [read]
    simp only [wordEquiv_val]
    exact ⟨h.2.2.2, (valid_mul m x h.1 h.2.1) ▸ bitsOf_lt (assembledWord m x 2)⟩
  · intro x y hx hy hr
    have h₀ := (wordEquiv w).injective (congrArg Prod.fst hr)
    have h₁ := (wordEquiv w).injective (congrArg Prod.snd hr)
    have h₂ : assembledWord m x 2 = assembledWord m y 2 := by
      apply bitsOf_injective w
      rw [← valid_mul m x hx.1 hx.2.1, ← valid_mul m y hy.1 hy.2.1, h₀, h₁]
    have h₃ := hx.2.1.trans hy.2.1.symm
    have hwords : assembledWord m x = assembledWord m y := by
      funext q
      fin_cases q <;> assumption
    let a := fun i => x (.inl (m.ext i))
    have hab : a = (fun i => y (.inl (m.ext i))) :=
      boundary_ext (fun q => congrFun hwords q)
    have ha : mulRelB w a = true := boundary_valid m x hx.1
    obtain ⟨z, _, hz⟩ := (m.parsimonious.2 a).1 ha
    have hx' := hz (x ∘ Sum.inl) ⟨fun _ => rfl, hx.1⟩
    have hy' := hz (y ∘ Sum.inl) ⟨fun i => (congrFun hab i).symm, hy.1⟩
    have hu : x ∘ Sum.inr = y ∘ Sum.inr := hx.2.2.1.trans
      ((congrArg (canonicalBorrows L₁ L₂ M) hwords).trans hy.2.2.1.symm)
    funext e
    cases e with
    | inl e => exact congrFun (hx'.trans hy'.symm) e
    | inr e => exact congrFun hu e
  · rintro ⟨i, j⟩ ⟨hij, hp⟩
    let z : Fin (2 ^ w) := ⟨i.val * j.val, hp⟩
    let a := boundaryWord ![(wordEquiv w).symm i, (wordEquiv w).symm j,
      (wordEquiv w).symm z, fun _ => false]
    have ha : mulRelB w a = true := by
      rw [mulRelB_iff]
      simp [a, bitsOf_word, z, show bitsOf (fun _ : Fin w => false) = 0 by simp [bitsOf]]
    obtain ⟨y, ⟨hy, ht⟩, _⟩ := (m.parsimonious.2 a).1 ha
    let x : AssemblyEdge m → Bool :=
      Sum.elim y (canonicalBorrows L₁ L₂ M (readWord a))
    have hwords : assembledWord m x = readWord a := by
      funext q k
      exact hy _
    have hread : read x = (i, j) := by
      change (wordEquiv w (assembledWord m x 0), wordEquiv w (assembledWord m x 1)) = _
      rw [hwords]
      simp [a]
    refine ⟨x, ⟨ht, ?_, ?_, ?_⟩, hread⟩
    · rw [hwords]
      simp [a]
    · rw [hwords]
      rfl
    · rw [hwords]
      simpa [a, bitsOf_word] using hij
  · intro x hx
    have hfit : (read x).1.val * (read x).2.val < 2 ^ w := by
      change (wordEquiv w _).val * (wordEquiv w _).val < 2 ^ w
      simp only [wordEquiv_val, valid_mul m x hx.1 hx.2.1]
      exact bitsOf_lt _
    have hacc : Accepted L₁ L₂ M (read x).1.val (read x).2.val := by
      simpa [read] using hx.2.2.2
    have hz : publicWord w ((read x).1.val * (read x).2.val) = assembledWord m x 2 := by
      apply bitsOf_injective w
      simp only [publicWord, bitsOf_word, Nat.mod_eq_of_lt hfit]
      simpa [read] using valid_mul m x hx.1 hx.2.1
    rw [rawAssembly_eval, ite_eq_left hx, one_mul, ite_eq_left ⟨hacc, hfit⟩, hz]
    simp [read]

end DLP.Net
