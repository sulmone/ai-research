/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateRowChronologyCm

public section

/-! Conjoin two ordinal-preserving private masks cell by cell. -/
namespace PrivateMaskConjunctionCm

open BitTape

inductive Port where | success | keys | out
  deriving DecidableEq

@[expose] instance : Fintype Port := ⟨{.success,.keys,.out}, by intro i; cases i <;> simp⟩

@[expose] def bank (success keys out : List Cell) : Store Port Cell
  | .success => success
  | .keys => keys
  | .out => out

private def action (b : Bool) : Port → Cmd Cell
  | .success => .pop
  | .keys => .pop
  | .out => .push (.bit b)

private def rule : Rule Port Cell Bool
  | true,v =>
    match v .success,v .keys with
    | some (.bit a),some (.bit b) => (true, action (a&&b))
    | _,_ => (false, fun _=>.stay)
  | false,_ => (false, fun _=>.stay)

private def pairPass := (Sweep.identity Port).call rule true false (fun _=>rfl)

private def orientLink : Link Bool Port where
  toSlot | false => some .out | true => some .success
  fromSlot | .out => some false | .success => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

private def orient := orientLink.subcall PrivateRowChronologyCm.flush
def block := pairPass.seq orient

private theorem scanned (a b : List Bool) (prior : List Cell) (same : a.length=b.length) :
    Runs rule true (bank (bits a) (bits b) prior) false
      (bank [] [] ((bits (List.zipWith (·&&·) a b)).reverse ++ prior)) (a.length+1) := by
  induction a generalizing b prior with
  | nil =>
    have h : b=[] := List.length_eq_zero_iff.mp same.symm
    subst b
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons x a ih =>
    cases b with
    | nil => simp at same
    | cons y b =>
      have now : Runs rule true (bank (bits (x::a)) (bits (y::b)) prior) true
          (bank (bits a) (bits b) (.bit (x&&y)::prior)) 1 :=
        Runs.one rfl (by intro i; cases i <;> rfl)
      have tail := ih b (.bit (x&&y)::prior) (Nat.succ.inj same)
      simpa only [List.zipWith_cons_cons, bits, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using now.trans tail

theorem exec (a b : List Bool) (same : a.length=b.length) :
    block.Exec (bank (bits a) (bits b) [])
      (bank (bits (List.zipWith (·&&·) a b)) [] [])
      (a.length+1+1+((bits (List.zipWith (·&&·) a b)).length+1)) := by
  let out := bits (List.zipWith (·&&·) a b)
  have scan := scanned a b [] same
  rw [List.append_nil] at scan
  have q : pairPass.Exec (bank (bits a) (bits b) []) (bank [] [] out.reverse) (a.length+1) :=
    (Sweep.identity Port).invoke (fun _=>rfl) scan (fun _=>rfl) (fun _=>rfl) (by intro i h; cases h)
  have go := orientLink.subrun (PrivateRowChronologyCm.flush_exec out []) (m:=bank [] [] out.reverse)
    (s:=bank out [] []) (by intro i; cases i <;> rfl)
    (by intro i; cases i; rfl; exact List.append_nil _)
    (by intro i h; cases i <;> first | rfl | cases h)
  exact q.seq go

end PrivateMaskConjunctionCm

#print axioms PrivateMaskConjunctionCm.exec
