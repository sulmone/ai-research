module

public import PrivateRadixQueriesCm

public section

/-! Read even boundary keys from the actual chronological observation
stream and turn them into low-first radix table records. -/
noncomputable section
namespace PrivateRadixBoundaryCm

open BitTape
open PrivateRadixQueriesCm (keys rowKeys primeKey boundaryKey)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000

private inductive Phase where
  | row | digits (keep : Bool) | separator | payload | close | done
  deriving DecidableEq, Fintype

@[expose] def bank (source reverse : List Cell) : Store Bool Cell
  | false => source
  | true => reverse

private def cmd (source reverse : Cmd Cell) : Bool → Cmd Cell
  | false => source
  | true => reverse

private def rule : Rule Bool Cell Phase
  | .row,v =>
    match v false with
    | some (.bit b) => (.digits (!b), cmd .pop (if b then .stay else .push (.bit false)))
    | some .last => (.separator, cmd .pop (.push .mark))
    | _ => (.done, cmd .stay .stay)
  | .digits keep,v =>
    match v false with
    | some (.bit b) => (.digits keep, cmd .pop (if keep then .push (.bit b) else .stay))
    | some .last =>
      if keep then (.separator, cmd .pop (.push .mark)) else (.row, cmd .pop .stay)
    | _ => (.done, cmd .stay .stay)
  | .separator,_ => (.payload, cmd .stay (.push .sep))
  | .payload,_ => (.close, cmd .stay (.push (.bit true)))
  | .close,_ => (.row, cmd .stay (.push .last))
  | .done,_ => (.done, fun _ => .stay)

private def scan := (Sweep.identity Bool).call rule .row .done (fun _ => rfl)

@[expose] def visible (w k : ℕ) : Bool := !((low k w).head?.getD false)

@[expose] def rows (w : ℕ) (ids : List ℕ) : List BitTape.Row :=
  (ids.filter (visible w)).map (fun k => (k,[true]))

private theorem keepDigits (word : List Bool) (source dest : List Cell) :
    Runs rule (.digits true) (bank (bits word ++ .last :: source) dest)
      .separator (bank source (.mark :: ((bits word).reverse ++ dest))) (word.length+1) := by
  induction word generalizing dest with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons b word ih =>
    have one : Runs rule (.digits true) (bank (bits (b::word) ++ .last :: source) dest) (.digits true)
        (bank (bits word ++ .last :: source) (.bit b :: dest)) 1 := .one rfl (by intro i; cases i <;> rfl)
    simpa only [bits, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using one.trans (ih (.bit b :: dest))

private theorem skipDigits (word : List Bool) (source dest : List Cell) :
    Runs rule (.digits false) (bank (bits word ++ .last :: source) dest)
      .row (bank source dest) (word.length+1) := by
  induction word with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons b word ih =>
    have one : Runs rule (.digits false) (bank (bits (b::word) ++ .last :: source) dest) (.digits false)
        (bank (bits word ++ .last :: source) dest) 1 := .one rfl (by intro i; cases i <;> rfl)
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using one.trans ih

private theorem finish (source dest : List Cell) :
    Runs rule .separator (bank source (.mark::dest)) .row
      (bank source (.last::.bit true::.sep::.mark::dest)) 3 := by
  have a : Runs rule .separator (bank source (.mark::dest)) .payload
      (bank source (.sep::.mark::dest)) 1 := .one rfl (by intro i; cases i <;> rfl)
  have b : Runs rule .payload (bank source (.sep::.mark::dest)) .close
      (bank source (.bit true::.sep::.mark::dest)) 1 := .one rfl (by intro i; cases i <;> rfl)
  have c : Runs rule .close (bank source (.bit true::.sep::.mark::dest)) .row
      (bank source (.last::.bit true::.sep::.mark::dest)) 1 := .one rfl (by intro i; cases i <;> rfl)
  exact (a.trans b).trans c

private theorem word_run (word : List Bool) (source dest : List Cell) :
    Runs rule .row (bank (bits word ++ .last :: source) dest) .row
      (bank source (if word.head?.getD false then dest
        else (pack word [] [true]).reverse ++ dest)) (word.length+5) := by
  cases word with
  | nil =>
    have begin : Runs rule .row (bank (.last::source) dest) .separator
        (bank source (.mark::dest)) 1 := .one rfl (by intro i; cases i <;> rfl)
    exact (begin.trans (finish source dest)).mono (by decide)
  | cons b word =>
    cases b with
    | false =>
      have begin : Runs rule .row (bank (bits (false::word) ++ .last :: source) dest) (.digits true)
          (bank (bits word ++ .last :: source) (.bit false::dest)) 1 := .one rfl (by intro i; cases i <;> rfl)
      have read := keepDigits word source (.bit false::dest)
      have endp := finish source ((bits word).reverse ++ .bit false::dest)
      have all := ((begin.trans read).trans endp).mono
        (show 1+(word.length+1)+3 ≤ (false::word).length+5 by simp; omega)
      simpa only [pack, bits, List.head?_cons, Option.getD_some, Bool.false_eq_true, ite_false, List.map_cons,
        List.map_nil, List.nil_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.singleton_append, List.append_assoc, List.cons_append, List.length_cons, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] using all
    | true =>
      have begin : Runs rule .row (bank (bits (true::word) ++ .last :: source) dest) (.digits false)
          (bank (bits word ++ .last :: source) dest) 1 := .one rfl (by intro i; cases i <;> rfl)
      have ran := begin.trans (skipDigits word source dest)
      have enlarged := ran.mono (show 1 + (word.length+1) ≤ (true::word).length+5 by simp; omega)
      exact enlarged

@[expose] def price (w q : ℕ) := q*(w+5)+1

private theorem scans (w : ℕ) (ids : List ℕ) (dest : List Cell) :
    Runs rule .row (bank (Tickets.plain w ids) dest) .done
      (bank [] ((BitTape.input w (rows w ids)).reverse ++ dest)) (price w ids.length) := by
  induction ids generalizing dest with
  | nil =>
    have done : Runs rule .row (bank [] dest) .done (bank [] dest) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa [Tickets.plain, rows, BitTape.input, BitTape.block, price] using done
  | cons k ids ih =>
    have r := word_run (low k w) (Tickets.plain w ids) dest
    rw [show (low k w).length = w by simp [low]] at r
    have g := ih (if (low k w).head?.getD false then dest else (pack (low k w) [] [true]).reverse ++ dest)
    have full := r.trans g
    cases keep : (digits k 0 w).head?.getD false <;>
      simpa only [Tickets.plain_cons, ScaleRun.maskRow, List.append_assoc, List.singleton_append,
        rows, visible, List.filter_cons, keep, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_false, ite_true, price, List.length_cons, Nat.succ_mul, List.map_cons,
        BitTape.input, BitTape.block, List.flatMap_cons, BitTape.stage, high, low, digits, List.reverse_nil, List.reverse_append,
        Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using full

private def reverseLink : Link Bool Bool where
  toSlot b := some (!b)
  fromSlot b := some (!b)
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def block := scan.seq (reverseLink.subcall PrivateRowChronologyCm.flush)

theorem exec (w : ℕ) (ids : List ℕ) (tail : List Cell) :
    block.Exec (bank (Tickets.plain w ids) tail) (bank (tail.reverse ++ BitTape.input w (rows w ids)) [])
      (price w ids.length + 1 + ((BitTape.input w (rows w ids)).length + tail.length + 1)) := by
  let dat := BitTape.input w (rows w ids)
  have first := (Sweep.identity Bool).invoke (fun _ => rfl) (scans w ids tail)
    (fun _ => rfl) (fun _ => rfl) (by intro i e; cases e)
  have turned := PrivateRowChronologyCm.flush_exec (tail.reverse ++ dat) []
  rw [List.reverse_append, List.reverse_reverse, List.length_append, List.length_reverse, List.append_nil] at turned
  have forward := reverseLink.subrun turned (m := bank [] (dat.reverse ++ tail)) (s := bank (tail.reverse ++ dat) [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro _ e; cases e)
  exact (first.seq forward).mono (by unfold dat; omega)

theorem visible_eq (w k : ℕ) (fit : k < 2^w) :
    visible w k = decide (k%2 = 0) := by
  cases w with
  | zero =>
    have e : k = 0 := by simp at fit; omega
    subst k
    rfl
  | succ w =>
    simp only [visible, low, digits, List.head?_cons, Option.getD_some, Nat.testBit_zero]
    by_cases h : k%2 = 0
    · simp [h]
    · have one : k%2 = 1 := by omega
      simp [one]

private theorem row_even (i : ℕ) (ps : List ℕ) :
    (rowKeys i ps).filter (fun k => decide (k%2=0)) = [boundaryKey i] := by
  induction ps with
  | nil => simp [rowKeys, boundaryKey]
  | cons p ps ih =>
    have odd : (primeKey p)%2 ≠ 0 := by unfold primeKey; omega
    simpa only [rowKeys, List.map_cons, List.cons_append, List.filter_cons, decide_eq_false odd,
      Bool.false_eq_true, ite_false] using ih

theorem boundaries (w i : ℕ) (rs : List (List ℕ)) (fit : ∀ k ∈ keys rs i, k < 2^w) :
    rows w (keys rs i) = (List.range' i rs.length).map (fun j => (boundaryKey j,[true])) := by
  have selected : (keys rs i).filter (visible w) =
      (keys rs i).filter (fun k => decide (k%2=0)) :=
    List.filter_congr (fun k h => visible_eq w k (fit k h))
  rw [rows, selected]
  have boundaryList (rs : List (List ℕ)) (i : ℕ) :
      (keys rs i).filter (fun k => decide (k%2=0)) = (List.range' i rs.length).map boundaryKey := by
    induction rs generalizing i with
    | nil => rfl
    | cons row rest ih =>
      rw [PrivateRadixQueriesCm.keys_cons, List.filter_append, row_even, ih]
      simp only [List.length_cons, List.range'_succ, List.map_cons, List.singleton_append]
  rw [boundaryList, List.map_map]
  rfl

end PrivateRadixBoundaryCm

#print axioms PrivateRadixBoundaryCm.exec
#print axioms PrivateRadixBoundaryCm.boundaries
