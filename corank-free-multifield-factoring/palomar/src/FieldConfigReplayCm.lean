/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapeMove
public import BitTapeDFSLoop
public import BitTapeOrderControl
import all BitTapeMove
import all BitTapeDFSLoop
import all BitTapeOrderControl

public section

/-! Replay a fixed finite set of resident configuration tapes into
blank work tapes, with an explicit charge for all copied cells. -/
noncomputable section
namespace FieldConfigReplayCm

open BitTape
open scoped Classical

variable {I : Type}

abbrev Tape (I : Type) := I ⊕ I

@[expose] def bank (resident work : Store I Cell) : Store (Tape I) Cell := Sum.elim resident work

@[expose] def result (resident work : Store I Cell) (slots : List I) : Store I Cell :=
  fun i => if i ∈ slots then resident i else work i

private def pause : Block (Tape I) := Order.Control.one (fun _ _ => .stay)

def block : List I → Block (Tape I)
  | [] => pause
  | i::is => (Block.copy (.inl i) (.inr i) Sum.inl_ne_inr).seq (block is)

@[expose] def price (resident : Store I Cell) : List I → ℕ
  | [] => 1
  | i::is => 3*(resident i).length+4+1+price resident is

theorem exec (resident work : Store I Cell) (slots : List I) (distinct : slots.Nodup)
    (blank : ∀ i ∈ slots, work i = []) :
    (block slots).Exec (bank resident work) (bank resident (result resident work slots))
      (price resident slots) := by
  induction slots generalizing work with
  | nil => exact Order.Control.exec _ _ _ (by rintro (_|_); rfl; rfl)
  | cons i is ih =>
    have absent : i ∉ is := (List.nodup_cons.mp distinct).1
    let next := result resident work [i]
    have one := Block.copy_exec (.inl i) (.inr i) Sum.inl_ne_inr
      (m := bank resident work) (s := bank resident next)
      rfl (blank i List.mem_cons_self) (by simp [bank, next, result]) (by
        rintro (j|j) h
        · rfl
        · have off : j ≠ i := fun e => h (congrArg Sum.inr e)
          simp [bank, next, result, off])
    have thenRun := ih next (List.nodup_cons.mp distinct).2 (by
      intro j h
      have off : j ≠ i := fun e => absent (e ▸ h)
      simpa only [next, result, List.mem_singleton, ite_eq_right off] using
        blank j (List.mem_cons_of_mem i h))
    have final : result resident next is = result resident work (i::is) := by
      funext j
      by_cases a : j ∈ is
      · simp [result, a]
      · by_cases b : j = i <;> simp [next, result, a, b]
    rw [final] at thenRun
    exact one.seq thenRun

end FieldConfigReplayCm

#print axioms FieldConfigReplayCm.exec
