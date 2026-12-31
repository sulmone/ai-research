/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowShellRequestFramesCm
public import NarrowCarrierArchiveFramesCm

public section

/-! Reframe the reached algebraic archive in one pass and prepare its shell requests. -/
noncomputable section
namespace NarrowArchiveShellMountCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowShellRequestFramesCm (raw kept bounds visits)
open BandShellRequestsCm (Request)

abbrev Archive := FieldArchiveDecodeCm.Tape
abbrev Tape := Archive ⊕ Walk.Port

@[expose] def bank (a : Store Archive Cell) (w : Store Walk.Port Cell) : Store Tape Cell := Sum.elim a w
@[expose] def input : Tape := .inl .source
@[expose] def output : Tape := .inr .src

private def framePort : Archive → Tape
  | .output=>output
  | p=>.inl p

private def frame := injection framePort (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)
private def format := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)

def block := (frame.subcall NarrowCarrierArchiveFramesCm.block).seq
  (format.subcall NarrowShellRequestFramesCm.block)

@[expose] def start (lo hi : ℕ) (as : List Cell) := bank (FieldArchiveDecodeCm.bank as [] [] [])
  (Walk.place [] (bounds lo hi) [])

@[expose] def endState (lo hi : ℕ) (qs : List Cell) := bank (FieldArchiveDecodeCm.bank [] [] [] [])
  (Walk.place qs (bounds lo hi) [])

@[expose] def price (M : ℕ) (rs : List (Option Request)) :=
  2*(batch raw rs).length+rs.length+2+1+Walk.price NarrowShellRequestFramesCm.code M rs.length

theorem reached (lo hi M : ℕ) (rs : List (Option Request))
    (fit : ∀ r∈rs, visits r≤M ∧ TreeIO.width (raw r)≤M ∧ TreeIO.width (bounds lo hi)≤M ∧
      (kept r).length≤M ∧ ∀ a∈r.toList,a.lower=lo ∧ a.upper=hi) :
    block.Exec (start lo hi (FieldArchiveDecodeCm.archive (rs.map raw)))
      (endState lo hi (batch BandShellRequestsCm.input (rs.filterMap id))) (price M rs) := by
  let before := start lo hi (FieldArchiveDecodeCm.archive (rs.map raw))
  let ready := endState lo hi (batch raw rs)
  let done := endState lo hi (rs.flatMap kept)
  have shifted := NarrowCarrierArchiveFramesCm.reached (rs.map raw)
  rw [show batch id (rs.map raw)=batch raw rs by simp only [batch,List.flatMap_map,id_eq],List.length_map] at shifted
  have first := frame.subrun shifted (m:=before) (s:=ready)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (i|p) off
      · cases i <;> first | rfl | cases (off.symm.trans (frame.forward .source (.inl .source) rfl))
      · cases p <;> first | rfl | cases (off.symm.trans (frame.forward .output output rfl)))
  have last := format.subrun (NarrowShellRequestFramesCm.reached lo hi M rs fit)
    (m:=ready) (s:=done) (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|i) off
      · rfl
      · cases (off.symm.trans (format.forward i (.inr i) rfl)))
  rw [←NarrowShellRequestFramesCm.chronological rs]
  exact first.seq last

end NarrowArchiveShellMountCm

#print axioms NarrowArchiveShellMountCm.reached
