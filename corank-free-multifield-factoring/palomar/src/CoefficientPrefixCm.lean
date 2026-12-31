module

public import BitTapePreHitMainLoader
public import BitTapeOrderProduct
import all BitTapePreHitMainLoader
import all BitTapeOrderProduct

public section

/-! Read the reversed coefficient stream of one field. Its records use
separator cells, so a mark delimits the group from the next field. -/
namespace CoefficientPrefixCm

open BitTape BitTape.PreHit.Main
open BitTape.Order
open BitTape.Order.Stream (word words)

private def rule : Rule Loader.Reg Cell Bool
  | true, _ => (true, fun _ => .stay)
  | false, h =>
    match h .src with
    | none => (true, fun _ => .stay)
    | some c => if c = .mark then (true, fun i => if i = .src then .pop else .stay)
      else (false, Loader.command .rows c)

private theorem stopped : Stopped rule true := fun _ => rfl

def block : Block Loader.Reg := (Sweep.identity Loader.Reg).call rule false true stopped

private theorem chunk (v : Store Loader.Reg Cell) (xs s o : List Cell) (clean : Cell.mark ∉ xs) :
    Runs rule false (Loader.pair .rows v (xs ++ .mark::s) o) true
      (Loader.pair .rows v s (xs.reverse ++ o)) (xs.length + 1) := by
  induction xs generalizing o with
  | nil =>
    apply Runs.one rfl
    intro i; cases i <;> rfl
  | cons c xs ih =>
    have hd : c ≠ .mark := fun eq => clean (eq ▸ List.mem_cons_self)
    have tick : Runs rule false (Loader.pair .rows v ((c::xs) ++ .mark::s) o) false
        (Loader.pair .rows v (xs ++ .mark::s) (c::o)) 1 := by
      apply Runs.one
      · simp [rule, peek, Loader.pair, hd]
      · intro i; cases i <;> simp [rule, peek, Loader.pair, Loader.command, hd, Cmd.act]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact (tick.trans (ih _ (fun x => clean (List.mem_cons_of_mem _ x)))).mono (by omega)

private theorem word_clean (p : LiteralPublicOrder.Word) : Cell.mark ∉ word p := by
  induction p with
  | nil => simp [word]
  | cons a p ih => simp [Stream.word_cons, Stream.record, Stream.term_eq, bits, ih]

private theorem words_clean (ps : List LiteralPublicOrder.Word) : Cell.mark ∉ words ps := by
  induction ps with
  | nil => simp [words]
  | cons p ps ih => simp [Stream.words_cons, word_clean, ih]

@[expose] def encode (factors : List LiteralPublicOrder.Word) : List Cell := (words factors).reverse ++ [.mark]

theorem exec (s key modulus root low den out : List Cell) (factors : List LiteralPublicOrder.Word) :
    block.Exec (Loader.bank (encode factors ++ s) key [] modulus root low den out)
      (Loader.bank s key (words factors) modulus root low den out) ((words factors).length + 1) := by
  have run := chunk (Loader.bank [] key [] modulus root low den out) (words factors).reverse s []
    (by simp [words_clean])
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at run
  apply (Sweep.identity Loader.Reg).invoke stopped run
  · intro i
    cases i <;> first | rfl | simp only [encode, List.append_assoc, List.singleton_append] ; rfl
  · intro i; cases i <;> rfl
  · intro i e; cases e

end CoefficientPrefixCm

#print axioms CoefficientPrefixCm.exec
