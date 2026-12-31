/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MultiFieldFoldCm
public import PrivateRowChronologyCm
public import ExpandedRadixRecoveryCm

public section

/-! Pack a field directly from the reached reverse word streams.
The denominator polynomial is folded on tape before its field
descriptor is stored with the reached numerator stream. -/
noncomputable section
namespace SignedFieldPacketWriterCm

open BitTape BitTape.Order BitTape.Order.Stream
open LiteralPublicOrder (Word initial initial_length)
open ExpandedRadixRecoveryCm (injection injection_off)
open LiteralPhysicalFieldData (product)
open BitPublicOrderClock (productRun product_value)
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

inductive Extra where
  | numerator | forward | denominator | stem | packet
  deriving DecidableEq

@[expose] instance : Fintype Extra :=
  ⟨{.numerator, .forward, .denominator, .stem, .packet}, by intro i; cases i <;> simp⟩

abbrev Tape := Add.Port ⊕ Extra

@[expose] def bank (a : Store Add.Port Cell) (num forward den stem packet : List Cell) : Store Tape Cell
  | .inl i => a i
  | .inr .numerator => num
  | .inr .forward => forward
  | .inr .denominator => den
  | .inr .stem => stem
  | .inr .packet => packet

private def streamPort (src dst : Tape) : Bool → Tape
  | false => src
  | true => dst

private def wire (src dst : Tape) (apart : src ≠ dst) := injection (streamPort src dst) (by
  intro i j h; cases i <;> cases j <;> first | rfl | exact (apart h).elim | exact (apart h.symm).elim)

private def move (src dst : Tape) (apart : src ≠ dst) :=
  (wire src dst apart).subcall PrivateRowChronologyCm.flush

private theorem moved (src dst : Tape) (apart : src ≠ dst) (s t : Store Tape Cell)
    (contents : t dst = (s src).reverse ++ s dst) (empty : t src = [])
    (other : ∀ i, i ≠ src → i ≠ dst → s i = t i) :
    (move src dst apart).Exec s t ((s src).length+1) := by
  have h := PrivateRowChronologyCm.flush_exec (s src).reverse (s dst)
  rw [List.reverse_reverse, List.length_reverse] at h
  exact (wire src dst apart).subrun h
    (by intro b; cases b <;> rfl)
    (by intro b; cases b; exact empty.symm; exact contents.symm)
    (by
      intro i absent
      apply other i
      · intro eq
        subst i
        have hit : (wire src dst apart).fromSlot src = some false :=
          (wire src dst apart).forward false src rfl
        rw [hit] at absent
        cases absent
      · intro eq
        subst i
        have hit : (wire src dst apart).fromSlot dst = some true :=
          (wire src dst apart).forward true dst rfl
        rw [hit] at absent
        cases absent)

private def foldLink : Link Add.Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (_|_) i h <;> cases h
    rfl

private def orientation := move (.inr .denominator) (.inl .y) (by decide)
private def folded := foldLink.subcall Stream.fold
private def orientNum := move (.inr .numerator) (.inr .forward) (by decide)
private def putNum := move (.inr .forward) (.inr .packet) (by decide)
private def stamp (_ : View Tape Cell) : Tape → Cmd Cell
  | .inr .packet => .push .sep
  | _ => .stay
private def separator := Order.Control.one stamp
private def putDen := move (.inl .x) (.inr .packet) (by decide)
private def putStem := move (.inr .stem) (.inr .packet) (by decide)

def block := ((((((orientation.seq folded).seq orientNum).seq putNum).seq separator).seq putDen).seq putStem)

@[expose] def stem {N : ℕ} (p : MultiFieldFoldCm.Packet N) :=
  (word p.initial).reverse ++ [.sep] ++ (Height.nat N).reverse ++ [.sep] ++
    (Evaluate.enc p.root).reverse ++ [.sep] ++ (word p.modulus).reverse ++ [.sep]

@[expose] def price {N : ℕ} (A : ℕ) (p : MultiFieldFoldCm.Packet N) (den : List Word) :=
  ((words den).length+1) + 1 + 36*(productRun A p.modulus den p.initial).2 + 1 +
    ((words p.factors).length+1) + 1 + ((words p.factors).length+1) + 1 + 1 + 1 +
    ((word p.denominator).length+1) + 1 + ((stem p).length+1)

theorem exec {N : ℕ} (A : ℕ) (p : MultiFieldFoldCm.Packet N) (den : List Word)
    (nonempty : ∀ w ∈ den, w ≠ []) (exactDen : p.denominator = product p.modulus den)
    (tail : List Cell) :
    block.Exec (bank (Add.bank (word p.initial) [] (word p.modulus))
      (words p.factors).reverse [] (words den).reverse (stem p).reverse (.mark::tail))
      (bank (Add.bank [] [] (word p.modulus)) [] [] [] [] (p.entry ++ tail)) (price A p den) := by
  let num := words p.factors
  let sw := words den
  let low := word p.modulus
  let seed := word p.initial
  let result := word p.denominator
  let src := bank (Add.bank seed [] low) num.reverse [] sw.reverse (stem p).reverse (.mark::tail)
  let d := bank (Add.bank seed sw low) num.reverse [] [] (stem p).reverse (.mark::tail)
  let e := bank (Add.bank result [] low) num.reverse [] [] (stem p).reverse (.mark::tail)
  let f := bank (Add.bank result [] low) [] num [] (stem p).reverse (.mark::tail)
  let g := bank (Add.bank result [] low) [] [] [] (stem p).reverse (num.reverse ++ .mark::tail)
  let h := bank (Add.bank result [] low) [] [] [] (stem p).reverse (.sep :: (num.reverse ++ .mark::tail))
  let i := bank (Add.bank [] [] low) [] [] [] (stem p).reverse (result.reverse ++ (.sep :: (num.reverse ++ .mark::tail)))
  let out := bank (Add.bank [] [] low) [] [] [] [] (p.entry ++ tail)
  have prime := moved (.inr .denominator) (.inl .y) (by decide) src d (by
    change sw = sw.reverse.reverse ++ []; simp) rfl (by
    rintro (j|j) a b <;> cases j <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim)
  have fold := Stream.product_exec A p.modulus p.initial den p.positive
    (Field.not_nil p.positive (initial_length _ _)) nonempty
  have value : (productRun A p.modulus den p.initial).1 = p.denominator :=
    (product_value _ _ _ _).trans exactDen.symm
  rw [value] at fold
  have fold' := foldLink.subrun fold (m := d) (s := e) (fun _ => rfl) (fun _ => rfl) (by
    rintro (_|j) off
    · cases off
    · cases j <;> rfl)
  have one := moved (.inr .numerator) (.inr .forward) (by decide) e f
    (by change num = num.reverse.reverse ++ []; simp) rfl (by
      rintro (j|j) a b <;> cases j <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim)
  have two := moved (.inr .forward) (.inr .packet) (by decide) f g rfl rfl (by
    rintro (j|j) a b <;> cases j <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim)
  have marked := Order.Control.exec stamp g h (by rintro (j|j); rfl; cases j <;> rfl)
  have appended := moved (.inl .x) (.inr .packet) (by decide) h i rfl rfl (by
    rintro (j|j) a b <;> cases j <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim)
  have final := moved (.inr .stem) (.inr .packet) (by decide) i out (by
    change p.entry++tail = (stem p).reverse.reverse ++ (result.reverse ++ (.sep :: (num.reverse ++ .mark::tail)))
    simp only [MultiFieldFoldCm.Packet.entry, MultiFieldFoldCm.Packet.prefix, Params.piece,
      CoefficientPrefixCm.encode, stem, result, num, List.reverse_reverse, List.append_assoc,
      List.cons_append, List.nil_append]) rfl (by
    rintro (j|j) a b <;> cases j <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim)
  have all := ((((((prime.seq fold').seq one).seq two).seq marked).seq appended).seq final)
  simpa only [block, separator, orientation, folded, orientNum, putNum, putDen, putStem, price, src, e, f, d, g, h, i, out,
    bank, num, sw, result, Add.bank, List.length_reverse] using all

end SignedFieldPacketWriterCm

#print axioms SignedFieldPacketWriterCm.exec
