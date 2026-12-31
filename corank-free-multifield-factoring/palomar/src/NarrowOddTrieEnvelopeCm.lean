/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddSourceNeedCm
import all NarrowOddHitSelectCm

@[expose] public section

/-! A reached hit removes an existing trie value without growing the
trie. Charge dictionary width to the measured source prime sizes. -/
noncomputable section
namespace NarrowOddTrieEnvelopeCm

open BitTape BitXCode
open TreeIO (width)
open NarrowOddHitSelectCm (Context required after final)
open NarrowOddSourceNeedCm (need initial)
open BandArchiveRationalParityCm (Archive)
open BandShellRequestsCm (Request)
open BandLowerDependenciesCm (within)

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 5800000
set_option linter.unusedSimpArgs false

private theorem nonempty_width (t : T) : 1 ≤ width t := by
  cases t <;> simp only [TreeIO.nil_width,TreeIO.pair_width] <;> omega

theorem writeWord_width (key : List Bool) (t v : T) :
    width (BitYTrie.writeWord t key v) ≤ width t+4*(key.length+1)+width v := by
  induction key generalizing t with
  | nil =>
    cases t <;> simp only [BitYTrie.writeWord,T.right,TreeIO.nil_width,TreeIO.pair_width,List.length_nil] <;>
      omega
  | cons b key ih =>
    cases t with
    | nil =>
      have cap := ih .nil
      cases b <;> simp only [BitYTrie.writeWord,T.left,T.right,TreeIO.nil_width,TreeIO.pair_width,List.length_cons] at cap ⊢ <;>
        omega
    | pair current next =>
      cases next with
      | nil =>
        have cap := ih .nil
        cases b <;> simp only [BitYTrie.writeWord,T.left,T.right,TreeIO.nil_width,TreeIO.pair_width,List.length_cons] at cap ⊢ <;>
          omega
      | pair left right =>
        cases b
        · have cap := ih left
          simp only [BitYTrie.writeWord,T.left,T.right,TreeIO.pair_width,List.length_cons] at cap ⊢
          omega
        · have cap := ih right
          simp only [BitYTrie.writeWord,T.left,T.right,TreeIO.pair_width,List.length_cons] at cap ⊢
          omega

theorem clearing_width (key : List Bool) (t : T) (live : BitYTrie.readWord t key≠.nil) :
    width (BitYTrie.writeWord t key .nil) ≤ width t := by
  induction key generalizing t with
  | nil =>
    cases t with
    | nil => exact (live rfl).elim
    | pair value next =>
      have used := nonempty_width value
      simp only [BitYTrie.writeWord,T.right,TreeIO.pair_width,TreeIO.nil_width]
      omega
  | cons b key ih =>
    cases t with
    | nil => exact (live (BitYTrie.readWord_nil _)).elim
    | pair value next =>
      cases next with
      | nil =>
        cases b <;> exact (live (BitYTrie.readWord_nil _)).elim
      | pair left right =>
        cases b
        · have cap := ih left (show BitYTrie.readWord left key≠.nil from live)
          simp only [BitYTrie.writeWord,T.left,T.right,TreeIO.pair_width]
          omega
        · have cap := ih right (show BitYTrie.readWord right key≠.nil from live)
          simp only [BitYTrie.writeWord,T.left,T.right,TreeIO.pair_width]
          omega

theorem hit_width (s : Context) (a : Archive) : width (after s a).need ≤ width s.need := by
  by_cases hit : required s a.parent
  · rw [after,ite_eq_left hit]
    exact clearing_width (BitYTrie.key a.parent) s.need hit
  · rw [after,ite_eq_right hit]

theorem final_width (s : Context) (as : List Archive) :
    width (final s as).need ≤ width s.need := by
  induction as generalizing s with
  | nil => exact le_rfl
  | cons a as ih =>
    exact (ih (after s a)).trans (hit_width s a)

def keyWidth (p : ℕ) := 4*(p.size+1)+width (.bit true)

theorem need_width (lo hi : ℕ) (ps : List ℕ) :
    width (need lo hi ps).need≤1+((ps.filter (within lo hi)).map keyWidth).sum := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    cases live : within lo hi p with
    | false => simpa [need,live] using ih
    | true =>
      have extra := writeWord_width (BitYTrie.key p) (need lo hi ps).need (.bit true)
      rw [BitYTrie.key_length] at extra
      simp only [need,live,ite_true,List.filter_cons,List.map_cons,List.sum_cons]
      change width (BitYTrie.write (need lo hi ps).need p (.bit true)) ≤ _
      unfold keyWidth at ih ⊢
      unfold BitYTrie.write
      omega

theorem wanted_bound (s : Request) : (initial s).count ≤ s.archive.algebraic.factors.length := by
  let fs := NarrowOddSourceNeedCm.terms s
  let odd := SparseParityRuns.flags id fs
  have includes : odd.toFinset⊆(fs.map Prod.fst).toFinset := by
    intro p seen
    have labeled := (SparseParityRuns.mem_flags id Function.injective_id fs p).mp (List.mem_toFinset.mp seen)
    apply List.mem_toFinset.mpr
    by_contra absent
    apply labeled
    unfold SparseParityRuns.weight
    have erased : fs.map (fun e=>if id e.1=id p then e.2 else 0)=fs.map (fun _=>0) := by
      apply List.map_congr_left
      intro e h
      exact ite_eq_right (fun he=>absent (List.mem_map.mpr ⟨e,h,he⟩))
    rw [erased]
    simp
  have no := SparseParityRuns.flags_nodup id fs
  have counted := Finset.card_le_card includes
  rw [List.toFinset_card_of_nodup no] at counted
  have simple : (fs.map Prod.fst).toFinset.card ≤ fs.length := by
    simpa only [List.length_map] using List.toFinset_card_le (fs.map Prod.fst)
  have chosen := (List.length_filter_le (within s.lower s.upper) odd).trans (counted.trans simple)
  rw [←NarrowOddSourceNeedCm.count_need] at chosen
  simpa only [initial,odd,fs,NarrowOddSourceNeedCm.terms,List.length_map] using chosen

end NarrowOddTrieEnvelopeCm

#print axioms NarrowOddTrieEnvelopeCm.writeWord_width
#print axioms NarrowOddTrieEnvelopeCm.final_width
#print axioms NarrowOddTrieEnvelopeCm.need_width
#print axioms NarrowOddTrieEnvelopeCm.wanted_bound
