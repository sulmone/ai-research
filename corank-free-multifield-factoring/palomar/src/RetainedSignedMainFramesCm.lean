/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompletedPrivatePrefixCm
public import InitialMainSignedLedgerCm
public import Batteries.Tactic.OpenPrivate
import all CompletedPrivatePrefixCm

public section

/-! Apply the qualified mask to the original signed Main frames.
Keep their opaque payloads and original chronology. -/
noncomputable section
namespace RetainedSignedMainFramesCm

open BitTape BitXCode BitTape.Packing
open CompletedPrivatePrefixCm (Tape bank)
open private flushLink flush frame frameRuns increment advance complete consume select lap from CompletedPrivatePrefixCm

set_option maxRecDepth 30000
set_option maxHeartbeats 3100000

abbrev Entry := T × Bool

@[expose] def inputRows (rs : List Entry) := rs.map Prod.fst
@[expose] def retained (rs : List Entry) := (rs.filter Prod.snd).map Prod.fst
@[expose] def decisions (rs : List Entry) := bits (rs.map Prod.snd)

@[expose] def framed (rs : List T) := batch id rs

private theorem copied (keep : Bool) (row : T) (out todo mask : List Cell) (n : ℕ) :
    (frame keep).Exec (bank out (Packing.segment row++todo) mask n)
      (bank (if keep then (Packing.segment row).reverse++out else out) todo mask n)
      ((Packing.segment row).length) := by
  have clean : Cell.last ∉ TreeIO.tape row := by simp [TreeIO.tape,bits]
  have run := frameRuns keep (TreeIO.tape row) clean out todo mask n
  have run' := (Sweep.identity Tape).invoke (fun _=>rfl) run (m:=bank out (Packing.segment row++todo) mask n)
    (s:=bank (if keep then (Packing.segment row).reverse++out else out) todo mask n)
    (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl)
    (by intro p h; cases h)
  simpa only [frame,Packing.segment,List.length_append,List.length_singleton] using run'

private def oneFee (r : Entry) (n : ℕ) :=
  (Packing.segment r.1).length + (if r.2 then 1+(2*Countdown.borrow (Countdown.code (n+1))+3) else 0) + 4

private theorem one (r : Entry) (out todo mask : List Cell) (n : ℕ) :
    lap.Exec (bank out (Packing.segment r.1++todo) (.bit r.2::mask) n)
      (bank (if r.2 then (Packing.segment r.1).reverse++out else out) todo mask (n+r.2.toNat)) [] (oneFee r n) := by
  rcases r with ⟨row,keep⟩
  cases keep with
  | false =>
    have raw := copied false row out todo (.bit false::mask) n
    have selected := Rational.Branch.choose_no (P:=(frame true).seq advance) (cond:=complete) rfl raw
    have next := Order.Control.exec consume (bank out todo (.bit false::mask) n) (bank out todo mask n)
      (by intro p; cases p <;> rfl)
    simpa only [lap, select, oneFee, Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ite_false, Nat.add_assoc]
      using (selected.seq next).draw
  | true =>
    let ready := (Packing.segment row).reverse++out
    have raw := copied true row out todo (.bit true::mask) n
    have tick := raw.seq (increment ready todo (.bit true::mask) n)
    have selected := Rational.Branch.choose_yes (D:=frame false) (cond:=complete) rfl tick
    have next := Order.Control.exec consume (bank ready todo (.bit true::mask) (n+1))
      (bank ready todo mask (n+1)) (by intro p; cases p <;> rfl)
    simpa only [lap, select, oneFee, Bool.toNat_true, ite_true, Nat.add_assoc] using (selected.seq next).draw

def scanFee : List Entry → ℕ → ℕ
  | [], _ => 0
  | r::rs, n => oneFee r n+2+scanFee rs (n+r.2.toNat)

private theorem scanned (rs : List Entry) (out : List Cell) (n : ℕ) :
    lap.Travel .archive (bank out (framed (inputRows rs)) (decisions rs) n)
      (bank ((framed (retained rs)).reverse++out) [] [] (n+(retained rs).length)) [] (scanFee rs n) := by
  induction rs generalizing out n with
  | nil => exact Draw.Runs.refl _ _
  | cons r rs ih =>
    let todo := framed (inputRows rs)
    let mask := decisions rs
    let ready := if r.2 then (Packing.segment r.1).reverse++out else out
    have active : bank out (Packing.segment r.1++todo) (.bit r.2::mask) n [] .archive ≠ [] := by
      change Packing.segment r.1 ++ todo ≠ []; simp [Packing.segment]
    have stepped := ((one r out todo mask n).travel active).trans (ih ready (n+r.2.toNat))
    rcases r with ⟨row,b⟩
    cases b <;>
      simpa only [scanFee, inputRows, retained, decisions, framed, batch, todo, mask, ready, id_eq,
        Prod.fst, Prod.snd, List.map_cons, List.flatMap_cons, List.filter_cons, List.reverse_append,
        Bool.false_eq_true, ite_true, ite_false, Bool.toNat_false, Bool.toNat_true, Nat.add_zero,
        List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, List.nil_append, List.append_assoc, bits]
        using stepped

@[expose] def block := CompletedPrivatePrefixCm.block

@[expose] def input (rs : List Entry) := bank (framed (inputRows rs)).reverse [] (decisions rs) 0
@[expose] def output (rs : List Entry) := bank (framed (retained rs)).reverse [] [] (retained rs).length
def fee (rs : List Entry) := (framed (inputRows rs)).length+1+1+(scanFee rs 0+1)

theorem exec (rs : List Entry) : block.Exec (input rs) (output rs) [] (fee rs) := by
  let raw := framed (inputRows rs)
  let ready := bank [] raw (decisions rs) 0
  have rewind := flushLink.subrun (PrivateRowChronologyCm.flush_exec raw []) (m:=input rs) (s:=ready)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i; rfl; exact List.append_nil _)
    (by intro i h; cases i <;> first | rfl | cases h)
  have pass := (scanned rs [] 0).exit rfl
  simpa only [block, CompletedPrivatePrefixCm.block, flush, fee, output, List.nil_append, List.append_nil,
    Nat.zero_add] using rewind.draw.seq pass

end RetainedSignedMainFramesCm

#print axioms RetainedSignedMainFramesCm.exec
