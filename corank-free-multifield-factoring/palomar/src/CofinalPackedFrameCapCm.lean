/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateArchiveCapCm
public import Batteries.Tactic.OpenPrivate
import all PrivateArchiveCapCm

@[expose] public section

/-! Apply the same physical prefix cap to the successful Main frames. -/
noncomputable section
namespace CofinalPackedFrameCapCm

open BitTape BitXCode BitTape.Packing
open PrivateArchiveCapCm (Port bank block)
open private rule row from PrivateArchiveCapCm
set_option autoImplicit false

private theorem capped {R : Type} (render : R → BitXCode.T) (n : ℕ) (rs : List R) (archive : List Cell) :
    Runs rule false (bank (batch render rs) archive (Arena.tally n)) true
      (bank (batch render (rs.drop n)) ((batch render (rs.take n)).reverse ++ archive) (Arena.tally (n - rs.length)))
      ((batch render (rs.take n)).length + 1) := by
  induction n generalizing rs archive with
  | zero =>
    simp only [List.drop_zero, List.take_zero, batch, List.flatMap_nil, List.reverse_nil,
      List.nil_append, Nat.zero_sub, List.length_nil, Nat.zero_add, Arena.tally, List.replicate_zero]
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  | succ n ih =>
    cases rs with
    | nil =>
      simp only [batch, List.take_nil, List.drop_nil, List.flatMap_nil, List.reverse_nil, List.nil_append,
        List.length_nil, Nat.sub_zero, Nat.zero_add]
      exact Runs.one rfl (by intro i; cases i <;> rfl)
    | cons a rs =>
      let frame := Packing.segment (render a)
      have head : Runs rule false (bank (frame ++ batch render rs) archive (.mark :: Arena.tally n))
          false (bank (batch render rs) (frame.reverse ++ archive) (Arena.tally n)) frame.length := by
        simpa only [frame, Packing.segment, TreeIO.tape, bits, List.append_assoc, List.singleton_append, List.length_append,
          List.length_singleton, List.length_map] using
          row (Arena.tally n) (TreeIO.word (render a)) (batch render rs) archive
      have step := head.trans (ih rs (frame.reverse ++ archive))
      simpa only [batch, List.flatMap_cons, List.take_succ_cons, List.drop_succ_cons, List.length_cons,
        Nat.succ_sub_succ_eq_sub, List.length_append, List.reverse_append, List.append_assoc,
        Arena.tally, List.replicate_succ, Nat.add_assoc, frame] using step

theorem exec {R : Type} (render : R → BitXCode.T) (n : ℕ) (rs : List R) (existing : List Cell) :
    block.Exec (bank (batch render rs) existing (Arena.tally n))
      (bank (batch render (rs.drop n)) ((batch render (rs.take n)).reverse ++ existing) (Arena.tally (n - rs.length)))
      ((batch render (rs.take n)).length + 1) :=
  (Sweep.identity Port).invoke (fun _ => rfl) (capped render n rs existing)
    (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h)


end CofinalPackedFrameCapCm

#print axioms CofinalPackedFrameCapCm.exec
