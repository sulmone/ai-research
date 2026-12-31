/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateRowChronologyCm
public import PrivateArrayQuotaMountCm

public section

/-! Make the raw class-slot frames from one resident Brown boot record
and the numeric proposal count. Each lap copies only its local frame. -/
noncomputable section
namespace PrivateBootArrayCm

open BitTape BitXCode

inductive Port where
  | boot | raw | counter | temporary | jobs
  deriving DecidableEq

@[expose] instance : Fintype Port :=
  ⟨{.boot, .raw, .counter, .temporary, .jobs}, by intro i; cases i <;> simp⟩

@[expose] def bank (boot raw counter temporary jobs : List Cell) : Store Port Cell
  | .boot => boot
  | .raw => raw
  | .counter => counter
  | .temporary => temporary
  | .jobs => jobs

private def makeLink (input output : Port) (different : input ≠ output) : Link Bool Port where
  toSlot i := some (if i then output else input)
  fromSlot i := if i = input then some false else if i = output then some true else none
  forward := by intro i j h; cases i <;> cases h <;> simp [different.symm]
  backward := by intro i j h; split_ifs at h <;> cases h <;> simp_all

private def numbers := makeLink .raw .counter (by decide)
private def frames := makeLink .temporary .jobs (by decide)

private def copy := Block.copy Port.boot Port.temporary (by decide)

private def separator (_ : View Port Cell) : Port → Cmd Cell
  | .jobs => .push .sep
  | _ => .stay

private def debit (_ : View Port Cell) : Port → Cmd Cell
  | .counter => .pop
  | _ => .stay

private def lap :=
  (((copy.seq (Order.Control.one separator)).seq (frames.subcall PrivateRowChronologyCm.flush)).seq
    (Order.Control.one debit))

def block := (numbers.subcall Expand.block).seq (lap.loop .counter)

@[expose] def frame (boot : T) := (TreeIO.tape boot).reverse ++ [.sep]

@[expose] def framesFor (boot : T) (horizon : ℕ) := (List.replicate horizon (frame boot)).flatten

@[expose] def lapPrice (boot : T) := 4 * TreeIO.width boot + 10

@[expose] def price (boot : T) (horizon : ℕ) :=
  Expand.price horizon.size horizon + 1 + (horizon * (lapPrice boot + 2) + 1)

private theorem lap_exec (boot : T) (raw count jobs : List Cell) :
    lap.Exec (bank (TreeIO.tape boot) raw (.mark :: count) [] jobs)
      (bank (TreeIO.tape boot) raw count [] (frame boot ++ jobs)) (lapPrice boot) := by
  let x := TreeIO.tape boot
  let start := bank x raw (.mark :: count) [] jobs
  let copied := bank x raw (.mark :: count) x jobs
  let labeled := bank x raw (.mark :: count) x (.sep :: jobs)
  let ready := bank x raw (.mark :: count) [] (frame boot ++ jobs)
  let out := bank x raw count [] (frame boot ++ jobs)
  have a : copy.Exec start copied (3 * x.length + 4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      intro i no
      cases i <;> first | rfl | exact (no rfl).elim)
  have b := Order.Control.exec separator copied labeled (by intro i; cases i <;> rfl)
  have flushed : PrivateRowChronologyCm.flush.Exec
      (PrivateRowChronologyCm.bank x (.sep :: jobs))
      (PrivateRowChronologyCm.bank [] (frame boot ++ jobs)) (x.length + 1) := by
    simpa only [frame, x, List.reverse_reverse, List.length_reverse, List.append_assoc, List.singleton_append] using
      PrivateRowChronologyCm.flush_exec x.reverse (.sep :: jobs)
  have c := frames.subrun flushed (m := labeled) (s := ready)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i z; cases i <;> first | rfl | cases z)
  have d := Order.Control.exec debit ready out (by intro i; cases i <;> rfl)
  have full := ((a.seq b).seq c).seq d
  have fit : ((3*x.length+4+1+1)+1+(x.length+1))+1+1 ≤ lapPrice boot := by
    have xx : x.length = TreeIO.width boot := TreeIO.tape_len boot
    unfold lapPrice
    omega
  exact full.mono fit

private theorem repeat_exec (boot : T) (raw : List Cell) (horizon : ℕ) (jobs : List Cell) :
    (lap.loop .counter).Exec
      (bank (TreeIO.tape boot) raw (Arena.tally horizon) [] jobs)
      (bank (TreeIO.tape boot) raw [] [] (framesFor boot horizon ++ jobs))
      (horizon * (lapPrice boot + 2) + 1) := by
  induction horizon generalizing jobs with
  | zero =>
    simpa only [Arena.tally, Nat.zero_mul, Nat.zero_add, framesFor, List.replicate_zero, List.flatten_nil, List.nil_append] using
      Block.exit lap (m := bank (TreeIO.tape boot) raw [] [] jobs) (i := Port.counter) rfl
  | succ n ih =>
    have next := (lap_exec boot raw (Arena.tally n) jobs).iter (by simp [bank])
      (ih (frame boot ++ jobs))
    have dest : framesFor boot (n+1) ++ jobs = framesFor boot n ++ (frame boot ++ jobs) := by
      simp [framesFor, List.replicate_add, List.flatten_append, List.append_assoc]
    rw [dest]
    apply next.mono
    rw [Nat.succ_mul]
    omega

theorem exec (boot : T) (horizon : ℕ) (jobs : List Cell) :
    block.Exec (bank (TreeIO.tape boot) (Compact.bin horizon) [] [] jobs)
      (bank (TreeIO.tape boot) (Compact.bin horizon) [] [] (framesFor boot horizon ++ jobs))
      (price boot horizon) := by
  let x := TreeIO.tape boot
  have start := numbers.subrun (Expand.exec (Nat.lt_size_self horizon))
    (m := bank x (Compact.bin horizon) [] [] jobs)
    (s := bank x (Compact.bin horizon) (Arena.tally horizon) [] jobs)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i off; cases i <;> first | rfl | cases off)
  exact start.seq (repeat_exec boot (Compact.bin horizon) horizon jobs)

end PrivateBootArrayCm

#print axioms PrivateBootArrayCm.exec
