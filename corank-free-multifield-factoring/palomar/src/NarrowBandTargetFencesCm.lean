/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandTargetDenseMountCm
public import BitTapeZeroBits
import all BitTapeZeroBits

public section

/-! Copy the actual lookup requests and derive one forward successor
fence from each encoded target ticket with a linear bit sweep. -/
noncomputable section
namespace NarrowBandTargetFencesCm

open BitTape
open ExpandedRadixRecoveryCm (injection)
open NarrowBandTargetDenseCm (fences)

set_option maxRecDepth 34500
set_option maxHeartbeats 5100000

inductive Port where
  | requests | source | scratch | reversed | output
  deriving DecidableEq

@[expose] instance : Fintype Port := ⟨{.requests,.source,.scratch,.reversed,.output},by intro i; cases i <;> decide⟩

private inductive PC
  | key | sep | body (carry : Bool) | turn | close | done
  deriving DecidableEq, Fintype

@[expose] def bank (requests source scratch reversed output : List Cell) : Store Port Cell
  | .requests=>requests
  | .source=>source
  | .scratch=>scratch
  | .reversed=>reversed
  | .output=>output

private def commands (src tmp rev : Cmd Cell) : Port → Cmd Cell
  | .source=>src
  | .scratch=>tmp
  | .reversed=>rev
  | _=>.stay

private def rule : Rule Port Cell PC
  | .key,v =>
    match v .source with
    | some (.bit _) => (.key,commands .pop .stay .stay)
    | some .mark => (.sep,commands .pop .stay .stay)
    | _ => (.done,commands .stay .stay .stay)
  | .sep,v =>
    if v .source=some .sep then (.body true,commands .pop .stay (.push .mark))
    else (.done,commands .stay .stay .stay)
  | .body carry,v =>
    match v .source with
    | some (.bit b) => (.body (b&&carry),commands .pop (.push (.bit (b != carry))) .stay)
    | some .last => (.turn,commands .pop .stay .stay)
    | _ => (.done,commands .stay .stay .stay)
  | .turn,v =>
    match v .scratch with
    | some c => (.turn,commands .stay .pop (.push c))
    | none => (.close,commands .stay .stay (.push .sep))
  | .close,_ => (.key,commands .stay .stay (.push .last))
  | .done,_ => (.done,commands .stay .stay .stay)

private theorem skip (digits : List Bool) (tail rev saved : List Cell) :
    Runs rule .key (bank saved (bits digits ++ .mark :: tail) [] rev []) .sep
      (bank saved tail [] rev []) (digits.length+1) := by
  induction digits with
  | nil => exact .one rfl (by intro p; cases p <;> rfl)
  | cons bit ds ih =>
    have one : Runs rule .key (bank saved (bits (bit::ds) ++ .mark :: tail) [] rev []) .key
        (bank saved (bits ds ++ .mark :: tail) [] rev []) 1 := .one rfl (by intro p; cases p <;> rfl)
    simpa only [List.length_cons,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using one.trans ih

private theorem read (digits : List Bool) (carry : Bool) (tail tmp rev saved : List Cell) :
    Runs rule (.body carry) (bank saved (bits digits ++ .last :: tail) tmp rev []) .turn
      (bank saved tail ((bits (Zero.bump carry digits)).reverse++tmp) rev []) (digits.length+1) := by
  induction digits generalizing carry tmp with
  | nil => exact .one rfl (by intro p; cases p <;> rfl)
  | cons b bs ih =>
    have one : Runs rule (.body carry) (bank saved (bits (b::bs) ++ .last :: tail) tmp rev []) (.body (b&&carry))
        (bank saved (bits bs ++ .last :: tail) (.bit (b != carry)::tmp) rev []) 1 :=
      .one rfl (by intro p; cases p <;> rfl)
    simpa only [Zero.bump,bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using one.trans (ih (b&&carry) _)

private theorem turns (word tail rev saved : List Cell) :
    Runs rule .turn (bank saved tail word rev []) .key
      (bank saved tail [] (.last::.sep::(word.reverse++rev)) []) (word.length+2) := by
  induction word generalizing rev with
  | nil =>
    have close : Runs rule .turn (bank saved tail [] rev []) .close (bank saved tail [] (.sep::rev) []) 1 :=
      .one rfl (by intro p; cases p <;> rfl)
    exact close.trans (.one rfl (by intro p; cases p <;> rfl))
  | cons a as ih =>
    have turn : Runs rule .turn (bank saved tail (a::as) rev []) .turn
        (bank saved tail as (a::rev) []) 1 := .one rfl (by intro p; cases p <;> rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using turn.trans (ih _)

private theorem one (q i w : ℕ) (tail rev saved : List Cell) :
    Runs rule .key (bank saved (BitTape.incoming w (q,low i w)++tail) [] rev []) .key
      (bank saved tail [] ((BitTape.ready w (i+1,[])).reverse++rev) []) (3*w+5) := by
  have a := skip (low q w) (.sep::bits (low i w) ++ .last::tail) rev saved
  have b : Runs rule .sep (bank saved (.sep::bits (low i w) ++ .last::tail) [] rev []) (.body true)
      (bank saved (bits (low i w) ++ .last::tail) [] (.mark::rev) []) 1 :=
    .one rfl (by intro p; cases p <;> rfl)
  have c := read (low i w) true tail [] (.mark::rev) saved
  simp only [Zero.bump_low,Bool.toNat_true,List.append_nil] at c
  have d := turns (bits (low (i+1) w)).reverse tail (.mark::rev) saved
  have input : BitTape.incoming w (q,low i w)++tail =
      bits (low q w) ++ .mark :: (.sep::bits (low i w) ++ .last::tail) := by
    simp [BitTape.incoming,BitTape.stage,pack,low,high,digits,bits,List.append_assoc]
  have output : .last::.sep::(bits (low (i+1) w) ++ .mark::rev)=
      (BitTape.ready w (i+1,[])).reverse++rev := by
    simp [BitTape.ready,BitTape.stage,pack,high,digits,bits,List.reverse_append,List.append_assoc]
  have all := ((a.trans b).trans c).trans d
  rw [input]
  rw [List.reverse_reverse,output] at all
  refine all.mono ?_
  simp only [low,digits_length,bits,List.length_map,List.length_reverse]
  omega

private theorem scanned (w i : ℕ) (targets : List ℕ) (rev saved : List Cell) :
    Runs rule .key (bank saved (Lookup.requests w (targets.zipIdx i)) [] rev []) .done
      (bank saved [] [] ((BitTape.output w (fences i (targets.map (fun _=>none)))).reverse++rev) [])
      (targets.length*(3*w+5)+1) := by
  induction targets generalizing i rev with
  | nil =>
    have halt : Runs rule .key (bank saved [] [] rev []) .done (bank saved [] [] rev []) 1 :=
      .one rfl (by intro p; cases p <;> rfl)
    simpa [Lookup.requests,Sparse.payloads,BitTape.input,BitTape.output,BitTape.block,fences] using halt
  | cons q qs ih =>
    have head := one q i w (Lookup.requests w (qs.zipIdx (i+1))) rev saved
    have tail := ih (i+1) ((BitTape.ready w (i+1,[])).reverse++rev)
    simpa only [Lookup.requests,List.zipIdx_cons,Sparse.payloads,List.map_cons,
      BitTape.input,BitTape.output,BitTape.block,List.flatMap_cons,BitTape.incoming,BitTape.ready,
      fences,List.reverse_append,List.append_assoc,List.length_cons,Nat.succ_mul,Nat.add_comm,
      Nat.add_assoc,Nat.add_left_comm] using head.trans tail

private def copy := Block.copy Port.requests Port.source (by decide)
private theorem stopped : Stopped rule .done := fun _=>by
  change (.done,commands .stay .stay .stay)=(PC.done,fun _=>.stay)
  congr 1
  funext p
  cases p <;> rfl

private def scan := (Sweep.identity Port).call rule .key .done stopped
private def flush := injection (fun b : Bool=>if b then Port.output else Port.reversed)
  (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

def block := (copy.seq scan).seq (flush.subcall PrivateRowChronologyCm.flush)

@[expose] def start (w : ℕ) (targets : List ℕ) := bank (Lookup.requests w targets.zipIdx) [] [] [] []
@[expose] def done (w : ℕ) (targets : List ℕ) :=
  bank (Lookup.requests w targets.zipIdx) [] [] [] (NarrowBandTargetDenseMountCm.targetFences w targets)

@[expose] def price (w : ℕ) (targets : List ℕ) :=
  3*(Lookup.requests w targets.zipIdx).length+4+1+(targets.length*(3*w+5)+1)+1+
    (NarrowBandTargetDenseMountCm.targetFences w targets).length+1

theorem reached (w : ℕ) (targets : List ℕ) :
    block.Exec (start w targets) (done w targets) (price w targets) := by
  let req := Lookup.requests w targets.zipIdx
  let fences := NarrowBandTargetDenseMountCm.targetFences w targets
  have copied : copy.Exec (start w targets) (bank req req [] [] []) (3*req.length+4) := by
    apply Block.copy_exec
    · rfl
    · rfl
    · exact List.nil_append _
    · intro i neq
      cases i <;> first | rfl | exact (neq rfl).elim
  have scannedRun := (Sweep.identity Port).invoke stopped (scanned w 0 targets [] req)
    (fun _=>rfl) (fun _=>rfl) (by intro p h; cases h)
  simp only [List.append_nil] at scannedRun
  have oriented := flush.subrun (PrivateRowChronologyCm.flush_exec fences [])
    (m:=bank req [] [] fences.reverse []) (s:=done w targets)
    (by intro p; cases p <;> rfl)
    (by intro p; cases p; rfl; exact List.append_nil _)
    (by
      intro p h
      cases p with
      | requests | source | scratch => rfl
      | reversed => rw [flush.forward false .reversed rfl] at h; cases h
      | output => rw [flush.forward true .output rfl] at h; cases h)
  simpa only [block,scan,price,req,fences,Nat.add_assoc] using (copied.seq scannedRun).seq oriented

end NarrowBandTargetFencesCm

#print axioms NarrowBandTargetFencesCm.reached
