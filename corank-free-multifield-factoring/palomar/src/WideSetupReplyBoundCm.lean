/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideLiteralSetupArchiveCm
public import SharedSlotTapeCm
public import Batteries.Tactic.OpenPrivate
import all SharedSlotTapeCm

@[expose] public section

/-! Bound the evaluator's literal answer in the Wide singleton observer,
including failed and proper-divisor returns on the same draw. -/
noncomputable section
namespace WideSetupReplyBoundCm

open BitTape BitXCode BitYCost BitYProbeCount
open TreeIO (width pair_width nil_width)
open BitYSetup.Field
open SharedRootDrawCm (noise)
open SharedSlotTapeCm (header visit ReplyFits)
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)
open WideLiteralSetupArchiveCm (rowTree answer)
open private drawBody finishBody from SharedSlotTapeCm

set_option autoImplicit false
set_option maxRecDepth 30500
set_option maxHeartbeats 6500000

def coefficientRoom (Q r B : ℕ) := Q.size+r.size+3*B+8

def room (N n Q r : ℕ) :=
  4*N.size+4*Q.size+4*r.size+(n+2)*(4*allBits N n Q r (noise N)+8)+
    (n+3)*(4*coefficientRoom Q r (allBits N n Q r (noise N))+8)+width fetch+100

private theorem options_width (xs : List (Option ℤ)) (B : ℕ)
    (fits : ∀ i,(Guard.read xs i).natAbs.size≤B) :
    width (Guard.tree xs)≤xs.length*(4*B+8)+1 := by
  induction xs with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact Nat.le_refl 1
  | cons x xs ih =>
    have first : (x.getD 0).natAbs.size ≤ B := fits 0
    have rest := ih (fun i=>fits (i+1))
    have head : width (maybe integer x) ≤ 4*B+7 := by
      cases x with
      | none => simp [maybe]
      | some a =>
        have h := BitTape.Private.Class.width_int a
        change a.natAbs.size≤B at first
        simp only [maybe,pair_width,nil_width]
        omega
    change width (.pair (maybe integer x) (Guard.tree xs))≤(xs.length+1)*(4*B+8)+1
    rw [pair_width,Nat.add_mul,Nat.one_mul]
    omega

private theorem pack_width (values : List T) (B : ℕ) (fits : ∀ v∈values,width v≤B) :
    width (packList values)≤values.length*(B+1)+1 := by
  induction values with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact Nat.le_refl 1
  | cons v values ih =>
    have first := fits v List.mem_cons_self
    have rest := ih (fun a h=>fits a (List.mem_cons_of_mem _ h))
    change width (.pair v (packList values))≤(values.length+1)*(B+1)+1
    rw [pair_width,Nat.add_mul,Nat.one_mul]
    omega

private theorem table_width {n : ℕ} (F : Form (n+2)) (B : ℕ) (fits : ∀ i,(F i).natAbs.size≤B) :
    width (fn F)≤width fetch+(n+3)*(4*B+6)+2 := by
  have packed := pack_width (List.ofFn fun i=>integer (F i)) (4*B+5) (by
    intro v h
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp h
    subst v
    exact (BitTape.Private.Class.width_int (F i)).trans (by have := fits i; omega))
  rw [List.length_ofFn] at packed
  have fit : width (packList (List.ofFn fun i=>integer (F i)))≤(n+3)*(4*B+6)+1 := by
    exact packed
  change width (.pair fetch (packList (List.ofFn fun i=>integer (F i))))≤_
  rw [pair_width]
  omega

private theorem field_bits {N n Q r : ℕ} [NeZero N] {xs : List (Option ℤ)} {F : Form (n+2)}
    (hit : BitNumericalFieldSetup.run (N:=N) Q r (baseForm N n Q r) xs=.row F)
    (sample : ∀ i,(Guard.read xs i).natAbs.size≤allBits N n Q r (noise N)) :
    ∀ i,(F i).natAbs.size≤coefficientRoom Q r (allBits N n Q r (noise N)) := by
  have got := PhysicalFieldSetup.returned (N:=N) Q r (baseForm N n Q r) xs F
    ((BitNumericalFieldSetup.run_eq (N:=N) Q r _ _).symm.trans hit)
  rw [got.coefficients]
  let B := allBits N n Q r (noise N)
  have limits (i : ℕ) : (Guard.coord (n+2) xs i).natAbs.size≤B := by
    unfold Guard.coord
    split
    · exact sample i
    · exact Nat.zero_le _
  intro i
  let a := if i.val=0 then (0:ℤ) else Guard.coord (n+2) xs (i.val-1)
  let b := Guard.coord (n+2) xs i.val
  have aFit : a.natAbs.size≤B := by
    dsimp only [a]
    split
    · exact Nat.zero_le _
    · exact limits _
  have bFit : b.natAbs.size≤B := limits _
  have high := BitYBird.int_size_mul (Q:ℤ) a
  have low := BitYBird.int_size_mul (r:ℤ) b
  have diff := BitYBird.int_size_add ((Q:ℤ)*a) (-((r:ℤ)*b))
  rw [Int.natAbs_neg,←sub_eq_add_neg] at diff
  have doubled := BitYBird.int_size_mul 2 ((Q:ℤ)*a-(r:ℤ)*b)
  have two : (2:ℤ).natAbs.size=2 := by decide
  have total := BitYBird.int_size_add (baseForm N n Q r i) (2*((Q:ℤ)*a-(r:ℤ)*b))
  have base := (base_bound N n Q r i).trans (show BitYSetup.Field.formBits N n Q r≤B from Nat.le_add_right _ _)
  rw [Int.natAbs_natCast] at high low
  simp only [MainParentChildIncidences.tapeForm,FifthIncoming.sampledForm,Guard.listed]
  change (baseForm N n Q r i+2*((Q:ℤ)*a-(r:ℤ)*b)).natAbs.size≤coefficientRoom Q r B
  unfold coefficientRoom
  omega

private theorem answer_width {N n Q r : ℕ} [NeZero N] {w left : List Bool} {xs : List (Option ℤ)}
    (drawn : RoughDyadicCoefficientCursor.run (noise N) N.size (n+2) w=some (xs,left)) :
    width (.pair (answer Q r xs (BitNumericalFieldSetup.run (N:=N) Q r (baseForm N n Q r) xs)) .nil)≤room N n Q r := by
  obtain ⟨_,len,lim⟩ := BitYGaussian.vector_out drawn
  let B := allBits N n Q r (noise N)
  have input : ∀ i,(Guard.read xs i).natAbs.size≤B := fun i=>(lim i).trans (Nat.le_add_left _ _)
  have options := options_width xs B input
  rw [len] at options
  have q := Genus.width_num Q
  have rr := Genus.width_num r
  cases found : BitNumericalFieldSetup.run (N:=N) Q r (baseForm N n Q r) xs with
  | failed =>
    have h : width (.pair Guard.failed .nil)≤100 := by decide
    exact h.trans (by unfold room; omega)
  | factor d good =>
    have bits := Nat.size_le_size good.2.1.le
    have dSize := Genus.width_num d
    have tag : width (.tag 2)≤20 := by decide
    change width (.pair (Guard.factor d) .nil)≤_
    simp only [Guard.factor,pair_width,nil_width]
    unfold room
    omega
  | row F =>
    have formed := table_width F (coefficientRoom Q r B) (field_bits found input)
    have tag : width (.tag 1)≤20 := by decide
    change width (.pair (rowTree Q r xs F) .nil)≤_
    simp only [rowTree,pair_width,nil_width]
    unfold room
    dsimp only [B] at formed options
    have more := Nat.mul_le_mul_left (n+3) (show 4*coefficientRoom Q r (allBits N n Q r (noise N))+6 ≤
      4*coefficientRoom Q r (allBits N n Q r (noise N))+8 by omega)
    omega

private theorem counted {N n Q r A D K : ℕ} [NeZero N] {u m v : T}
    (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K) (w : List Bool) :
    ∃ out, Call SharedSlotTapeCm.program (.pair (header N n Q r u) (.bits w)) out (visit N n Q r A D K) ∧
      width out≤room N n Q r := by
  let ρ := TreeIO.frame SharedSlotTapeCm.body (.pair (header N n Q r u) (.bits w)) .nil
  have a : Within .arg ρ (.pair (header N n Q r u) (.bits w)) 2 := Within.arg
  have setup := (Within.literal (y:=BitYGaussian.vector)).mk a.left.left
  have input := a.left.right.left.mk a.right
  have tick := Within.app setup input (BitYGaussian.vector_count (noise N) N.size (n+2) w)
  change Within drawBody ρ _ _ at tick
  cases drawn : RoughDyadicCoefficientCursor.run (noise N) N.size (n+2) w with
  | none =>
    rw [drawn] at tick
    exact ⟨.nil,Call.body ((Within.app Within.lam tick (Within.arg.no Within.literal)).mono
      (by unfold visit; omega)),by unfold room; rw [nil_width]; omega⟩
  | some p =>
    obtain ⟨xs,tail⟩ := p
    rw [drawn] at tick
    let reply := BitYGaussian.output (some (xs,tail))
    let ρ' := TreeIO.frame finishBody reply ρ
    have env : Within .outer ρ' ρ 3 := Within.outer
    have h := env.left.left.right.right
    have decoded : Within T.arg.fst.fst ρ' (Guard.tree xs) 4 := Within.arg.left.left
    have baseFits i := (base_bound N n Q r i).trans
      (Nat.le_add_right _ (FiniteGaussianCost.radius (noise N) N.size).size)
    have radius : (FiniteGaussianCost.radius (noise N) N.size).size≤allBits N n Q r (noise N) := Nat.le_add_left _ _
    have finished := WideLiteralSetupArchiveCm.finalize h.left h.right.left Within.literal h.right.right.left
      h.right.right.right decoded left right calls baseFits drawn radius
    have endRun : Within finishBody ρ'
        (.pair (answer Q r xs (BitNumericalFieldSetup.run (N:=N) Q r (baseForm N n Q r) xs)) .nil) _ :=
      Within.arg.yes (finished.mk Within.literal)
    exact ⟨_,Call.body ((Within.app Within.lam tick endRun).mono (by unfold visit allBits; omega)),answer_width drawn⟩

theorem replyFits {N n Q r A D K : ℕ} [NeZero N] {u m v : T}
    (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K) :
    ReplyFits N n Q r A D K u (room N n Q r) := by
  intro w _ actual ran
  obtain ⟨out,proved,limit⟩ := counted left right calls w
  obtain ⟨b,c,p,actualRun⟩ := ran
  obtain ⟨b',c',p',provedRun⟩ := proved
  obtain ⟨rfl,rfl⟩ := T.pair.inj (p.symm.trans p')
  rw [BitYProbeCount.evaluation_unique actualRun.value provedRun.value]
  exact limit

end WideSetupReplyBoundCm

#print axioms WideSetupReplyBoundCm.replyFits
