/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandHistoryRequestCm
public import BitTapePrePrologueRate
import all BitTapePrePrologueRate
import all NarrowBandWindowRequestsCm
import all CompactSourceTemplateCm

@[expose] public section

/-! Bound every request-emission call by the live numerical width and
the single resident band suffix. -/
noncomputable section
namespace NarrowBandHistoryRequestBoundsCm

open BitTape BitXCode BitTape.Packing
open CompactSourceTemplateCm (Window)
open BandTargetWindowFramesCm (windows)
open BandDemandTargetMountCm (keys)
open NarrowBandWindowRequestsCm (Job jobs input room context output)

set_option maxRecDepth 36000
set_option maxHeartbeats 5800000
set_option synthInstance.maxSize 100000

def cap (band : Window) (w : ℕ) : ℕ := TreeIO.width band.tree.right+8*w+40

private theorem job_at (w i : ℕ) (ts : List Window) (count : i+ts.length≤2^w)
    (keyRoom : ∀ t∈ts,t.prime<2^w) (j : Job) (member : j∈jobs w i ts count keyRoom) :
    j.width=w ∧ j.target∈ts := by
  induction ts generalizing i with
  | nil => cases member
  | cons t tail ih =>
    have next : i+1+tail.length≤2^w := by simp only [List.length_cons] at count; omega
    let j₀ : Job := ⟨t,i,w,keyRoom t List.mem_cons_self,by omega⟩
    have h : j∈j₀::jobs w (i+1) tail next (fun x hm=>keyRoom x (List.mem_cons_of_mem _ hm)) := member
    rcases List.mem_cons.mp h with same|rest
    · subst j
      exact ⟨rfl,List.mem_cons_self⟩
    · obtain ⟨a,b⟩ := ih (i+1) next _ rest
      exact ⟨a,List.mem_cons_of_mem _ b⟩

private theorem frame (band : Window) (w : ℕ) (t : Window) (same : t.tree.right = band.tree.right)
    (primeFit : t.prime < 2^w) : TreeIO.width t.tree ≤ TreeIO.width band.tree.right+4*w+2 := by
  have width := (BitTape.PrePrologue.numWidth t.prime).trans (by
    have h := Nat.size_le.mpr primeFit
    omega : 4*t.prime.size+1≤4*w+1)
  have shape : t.tree = .pair (num t.prime) band.tree.right := by
    rw [←same]
    rfl
  rw [shape,TreeIO.pair_width]
  omega

theorem bounded (band : Window) (requests : List (List ℕ)) :
    NarrowBandHistoryRequestCm.fits band requests (cap band (AnchorBandBody.codeWidth requests)) := by
  let w := AnchorBandBody.codeWidth requests
  let ts := windows band (keys requests)
  let size := NarrowBandWindowRequestsCm.demand_fits requests
  have count : 0+ts.length≤2^w := by simpa only [ts,w,windows,List.length_map,Nat.zero_add] using size.1.le
  have keyRoom : ∀ t∈ts,t.prime<2^w := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact size.2 p hp
  change ∀ j∈jobs w 0 ts count keyRoom, room j≤cap band w ∧
    TreeIO.width (input j)≤cap band w ∧ TreeIO.width (context w j.index)≤cap band w ∧
      TreeIO.width (context w (j.index+1))≤cap band w ∧ (output j).length≤cap band w
  intro j mem
  obtain ⟨width,member⟩ := job_at w 0 ts count keyRoom j mem
  have tFit : j.target.prime<2^w := keyRoom j.target member
  have iFit : j.index<2^w := by simpa only [width] using j.indexFit
  have tSize := Nat.size_le.mpr tFit
  have iSize := Nat.size_le.mpr iFit
  have iNext : (j.index+1).size≤w+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have p : 0<2^w := Nat.pow_pos (by decide)
    omega
  have wSize := BitYSparse.self_size w
  have c0 := BitTape.PrePrologue.numWidth j.index
  have c1 := BitTape.PrePrologue.numWidth (j.index+1)
  have cw := BitTape.PrePrologue.numWidth w
  have same : j.target.tree.right=band.tree.right := by
    obtain ⟨p,_,eq⟩ := List.mem_map.mp member
    rw [←eq]
    rfl
  have smallInput := frame band w j.target same tFit
  have packed : (output j).length=2*w+3 := by
    rw [NarrowBandWindowRequestsCm.output,Lookup.requests_length,width,List.length_singleton,one_mul]
  unfold cap room NarrowBandWindowRequestsCm.input context
  simp only [TreeIO.pair_width,width,packed]
  omega

end NarrowBandHistoryRequestBoundsCm

#print axioms NarrowBandHistoryRequestBoundsCm.bounded
