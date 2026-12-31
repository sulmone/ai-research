/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPackedFrameCapCm
public import RetainedSignedMainFramesCm
public import MainOutcomeBitsCm
public import PrivateRowChronologyCm

public section

/-! Cap the successful Main reports in physical chronological order.
Keep their original ordinals and complete frames. -/
noncomputable section
namespace CofinalCappedSuccessfulMainCm

open BitTape BitXCode BitTape.Packing
open CappedPrivateDescendantDemandCm (Record frame)
open MainOutcomeBitsCm (flags successful)
open RetainedSignedMainFramesCm (Entry)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35500
set_option maxHeartbeats 7800000

private def injection {I J : Type} (f : I → J) (hinj : Function.Injective f) : Link I J where
  toSlot i := some (f i)
  fromSlot j := if h : ∃ i, f i = j then some (Classical.choose h) else none
  forward := by
    intro i j h
    simp only [Option.some.injEq] at h
    subst h
    rw [dif_pos (show ∃ x, f x = f i from ⟨i, rfl⟩)]
    congr 1
    exact hinj (Classical.choose_spec (show ∃ x, f x = f i from ⟨i, rfl⟩))
  backward := by
    intro j i h
    split at h
    · rename_i h'
      simp only [Option.some.injEq] at h
      subst h
      simp only [Option.some.injEq]
      exact Classical.choose_spec h'
    · cases h

abbrev Tape := CompletedPrivatePrefixCm.Tape ⊕ PrivateArchiveCapCm.Port
abbrev StoreT := Store Tape Cell

def input (rows : List Entry) (cap : ℕ) : StoreT :=
  Sum.elim (RetainedSignedMainFramesCm.input rows) (PrivateArchiveCapCm.bank [] [] (Arena.tally cap))

def output (rows : List Entry) (cap : ℕ) : StoreT :=
  Sum.elim (CompletedPrivatePrefixCm.bank [] [] [] (RetainedSignedMainFramesCm.retained rows).length)
    (PrivateArchiveCapCm.bank (batch id ((RetainedSignedMainFramesCm.retained rows).drop cap))
      (batch id ((RetainedSignedMainFramesCm.retained rows).take cap)).reverse
      (Arena.tally (cap - (RetainedSignedMainFramesCm.retained rows).length)))

private def filterLink := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def capLink := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)
private def reverseAt : Bool→Tape
  | false=>.inl .resident
  | true=>.inr .src
private def reverseLink := injection reverseAt (by intro a b h; cases a <;> cases b <;> cases h <;> rfl)

private def qualify := filterLink.drawSub RetainedSignedMainFramesCm.block
private def chronological := reverseLink.subcall PrivateRowChronologyCm.flush
private def cap := capLink.subcall PrivateArchiveCapCm.block

def block := (qualify.seq chronological.draw).seq cap.draw

@[expose] def fee (rows : List Entry) (n : ℕ) :=
  RetainedSignedMainFramesCm.fee rows+1+((batch id (RetainedSignedMainFramesCm.retained rows)).length+1)+1+
    ((batch id ((RetainedSignedMainFramesCm.retained rows).take n)).length+1)

theorem reached (rows : List Entry) (n : ℕ) :
    block.Exec (input rows n) (output rows n) [] (fee rows n) := by
  let countStore := PrivateArchiveCapCm.bank [] [] (Arena.tally n)
  let selected := RetainedSignedMainFramesCm.retained rows
  let raw := batch id selected
  let afterFilter := Sum.elim (RetainedSignedMainFramesCm.output rows) countStore
  let empty := CompletedPrivatePrefixCm.bank [] [] [] selected.length
  let beforeCap := Sum.elim empty (PrivateArchiveCapCm.bank raw [] (Arena.tally n))
  have filtered := filterLink.drawRun (RetainedSignedMainFramesCm.exec rows)
    (m:=input rows n) (s:=afterFilter) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|i) outside
      · cases (outside.symm.trans (filterLink.forward i (.inl i) rfl))
      · rfl)
  have oriented := reverseLink.subrun (PrivateRowChronologyCm.flush_exec raw [])
    (m:=afterFilter) (s:=beforeCap) (by intro p; cases p <;> rfl)
    (by
      intro p
      cases p with
      | false => rfl
      | true =>
        simp [Link.get, reverseLink, injection, reverseAt, beforeCap,
          PrivateRowChronologyCm.bank, PrivateArchiveCapCm.bank, raw, selected]) (by
      rintro (p|p) outside
      · cases p <;> first | rfl | cases (outside.symm.trans (reverseLink.forward false (.inl .resident) rfl))
      · cases p <;> first | rfl | cases (outside.symm.trans (reverseLink.forward true (.inr .src) rfl)))
  have bounded := capLink.subrun (CofinalPackedFrameCapCm.exec id n selected [])
    (m:=beforeCap) (s:=output rows n) (fun _=>rfl) (by
      intro p
      cases p <;> simp [Link.get, output, selected, PrivateArchiveCapCm.bank, capLink, injection]) (by
      rintro (p|p) outside
      · rfl
      · cases (outside.symm.trans (capLink.forward p (.inr p) rfl)))
  simpa only [block,qualify,chronological,cap,fee,List.append_nil] using (filtered.seq oriented.draw).seq bounded.draw

theorem tagged {A : Type} (write : A→T) (keep : A→Bool) (xs : List A) :
    RetainedSignedMainFramesCm.retained ((xs.map write).zip (xs.map keep))=(xs.filter keep).map write := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases accepted : keep x <;> simp [RetainedSignedMainFramesCm.retained,accepted,←ih]

theorem receipts {N : ℕ} (lo hi : ℕ) (rs : List (Record N)) :
    RetainedSignedMainFramesCm.retained ((rs.map (frame lo hi)).zip (flags rs)) =
      (rs.filter (fun r=>successful r.2)).map (frame lo hi) :=
  tagged (frame lo hi) (fun r=>successful r.2) rs

theorem stock_inventory {N : ℕ} (columns : ℕ) (records : List (Record N))
    (enough : 64*columns ≤ (flags records).count true) :
    let main := (records.filter (fun r=>successful r.2)).take (64*columns)
    main.length=64*columns ∧ (flags main).count true=64*columns := by
  intro main
  have allLength : ∀ (rs : List (Record N)),
      (rs.filter (fun r=>successful r.2)).length = (flags rs).count true := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      cases yes : successful r.2 <;> simp [flags, yes, ih]
  have enoughRows : 64*columns ≤ (records.filter (fun r=>successful r.2)).length := by
    rw [allLength records]
    exact enough
  have capped : main.length=64*columns := by
    change ((records.filter (fun r=>successful r.2)).take (64*columns)).length=64*columns
    rw [List.length_take, Nat.min_eq_left enoughRows]
  have each (r : Record N) (mem : r∈main) : successful r.2=true :=
    (List.mem_filter.mp (List.mem_of_mem_take mem)).2
  have full : ∀ (rs : List (Record N)), (∀ r∈rs, successful r.2=true) →
      (flags rs).count true = rs.length := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro good
      have first := good r List.mem_cons_self
      have later := ih (fun r h => good r (List.mem_cons_of_mem _ h))
      have eq1 : flags (r :: rs) = true :: flags rs := by simp [flags, first]
      rw [eq1, List.count_cons_self, List.length_cons, later]
  exact ⟨capped, (full main each).trans capped⟩

end CofinalCappedSuccessfulMainCm

#print axioms CofinalCappedSuccessfulMainCm.reached
#print axioms CofinalCappedSuccessfulMainCm.receipts
#print axioms CofinalCappedSuccessfulMainCm.stock_inventory
