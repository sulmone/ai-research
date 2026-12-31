/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOrderedGroupReaderCm
public import NarrowGroupedPassCm
public import BitTapeGenusWord
import all BitTapeGenusWord
import all NarrowGroupFramesCm
import all NarrowGroupedPassCm

@[expose] public section

/-! The frame writer reaches only its initial address and the actual
previous input address. Bound those states directly in the original
frame writer. -/
noncomputable section
namespace NarrowChronologicalGroupFramesCm

open BitTape BitXCode BitYBackend BitTape.Packing
open TreeIO (width)
open NarrowAddressRequestCm (Address address)
open NarrowGroupFramesCm (Job template context emitted stream last visits program block counted groupInput)

set_option autoImplicit false
set_option maxRecDepth 34500
set_option maxHeartbeats 6400000

def Fits {N : ℕ} (cap M : ℕ) (js : List (Job N)) :=
  ∀ j∈js, visits cap j ≤ M ∧ width (template j) ≤ M ∧
    width (context (some (address j.request)) cap) ≤ M ∧ ∀ old,(emitted old cap j).length ≤ M

theorem reached {N : ℕ} (cap M : ℕ) (js : List (Job N)) (old : Option Address)
    (initial : width (context old cap) ≤ M) (fits : Fits cap M js) :
    NarrowGroupFramesCm.block.Exec (Walk.place (batch template js) (context old cap) [])
      (Walk.place (stream cap old js) (context (last old js) cap) [])
      (Walk.price program M js.length) := by
  apply Walk.Rounds.exec
  induction js generalizing old with
  | nil => exact .stop _
  | cons j js ih =>
    obtain ⟨time,form,next,out⟩ := fits j List.mem_cons_self
    have head : Walk.Step program M (template j) (context old cap) (emitted old cap j)
        (context (some (address j.request)) cap) :=
      ⟨_,counted old cap j,time,form,initial,next,out old⟩
    exact .step head (ih _ next (fun j h=>fits j (List.mem_cons_of_mem _ h)))

private theorem bits_le_width (xs : List Bool) : xs.length ≤ width (.bits xs) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    change xs.length+1 ≤ width (.pair (.bit b) (.bits xs))
    rw [TreeIO.pair_width]
    omega

private theorem size_le_width (n : ℕ) : n.size ≤ width (num n) := by
  have fit := bits_le_width (BitXHeap.encode n.size n)
  rw [BitXHeap.encode_length] at fit
  exact fit

private theorem address_size {N : ℕ} (j : Job N) :
    j.request.s.Q.size+j.request.s.r.size ≤ width (template j) := by
  have q := size_le_width j.request.s.Q
  have r := size_le_width j.request.s.r
  unfold template Trial.request BitYPublic.Floor.Strip.tree
  simp only [TreeIO.pair_width]
  omega

def room (L C : ℕ) := 2000*(L+C+1)

theorem initial (cap L C : ℕ) (slots : cap.size ≤ C) : width (context none cap) ≤ room L C := by
  have size := Genus.width_num cap
  simp only [context,Option.elim_none,TreeIO.nil_width,TreeIO.pair_width,room]
  omega

theorem fits {N : ℕ} {cap L C : ℕ} (js : List (Job N)) (slots : cap.size ≤ C)
    (frames : ∀ j∈js,width (template j) ≤ L) : Fits cap (room L C) js := by
  intro j present
  have capBits := Genus.width_num cap
  have addr := (address_size j).trans (frames j present)
  have Q := Genus.width_num j.request.s.Q
  have r := Genus.width_num j.request.s.r
  have base := frames j present
  have head : width (groupInput cap j) ≤ L+4*C+2 := by
    change width (.pair (template j) (num cap)) ≤ _
    rw [TreeIO.pair_width]
    omega
  refine ⟨?_,base.trans (by unfold room; omega),?_,?_⟩
  · unfold visits NarrowAddressRequestCm.visits room
    omega
  · simp only [context,Option.elim_some,NarrowAddressRequestCm.word,address,TreeIO.pair_width,room]
    omega
  · intro old
    unfold emitted room Packing.segment
    split <;> simp only [List.nil_append,List.cons_append,List.length_cons,List.length_append,List.length_nil,
      TreeIO.tape_len] <;> omega

theorem flat_width {N : ℕ} {entry : T} {cap L C raw : ℕ}
    (plans : List (@NarrowOrderedGroupReaderCm.Plan N entry cap L C raw)) :
    ∀ j∈NarrowAddressRunsCm.joined (plans.map NarrowOrderedGroupReaderCm.Plan.group),width (template j) ≤ L := by
  intro j occurs
  obtain ⟨g,hg,hj⟩ := List.mem_flatMap.mp occurs
  obtain ⟨plan,_,rfl⟩ := List.mem_map.mp hg
  have packet : template j∈plan.group.raw := List.mem_map_of_mem hj
  rw [←plan.ready.templates] at packet
  obtain ⟨f,h,eq⟩ := List.mem_map.mp packet
  rw [←eq]
  exact f.ready.2.1.trans (plan.ready.widths f h).1

end NarrowChronologicalGroupFramesCm

#print axioms NarrowChronologicalGroupFramesCm.reached
#print axioms NarrowChronologicalGroupFramesCm.fits
#print axioms NarrowChronologicalGroupFramesCm.flat_width
