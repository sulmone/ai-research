/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripCountCm
public import GroupedAuxReachedLawCm
public import AcceptedFieldArchiveCm

@[expose] public section

/-! Decode an accepted chronological group by its actual fair read.
Every accepted field keeps the address used for that group's draw. -/
noncomputable section
namespace NarrowGroupedStripRawArchiveCm

open BitTape
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open AcceptedFieldArchiveCm (accepted)
open NarrowAddressRequestCm (Address address)
open GroupedAuxFairCm (group Coefficients)
open BitYSetup.Field (baseForm)
open NarrowAddressRunsCm (Group Valid joined)

set_option maxRecDepth 27500
set_option maxHeartbeats 4100000

variable {N n : ℕ}

def addresses (os : List (Outcome N (Accepted n))) : List Address :=
  (accepted os).map (fun a=>(a.Q,a.r))

theorem acceptance_append (xs ys : List (Outcome N (Accepted n))) :
    addresses (xs++ys)=addresses xs++addresses ys := by
  simp only [addresses,accepted,List.filterMap_append,List.map_append]

theorem acceptance_reverse (xs : List (Outcome N (Accepted n))) :
    addresses xs.reverse=(addresses xs).reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have cons : addresses (x::xs)=addresses [x]++addresses xs := acceptance_append [x] xs
    rw [List.reverse_cons,acceptance_append,cons,List.reverse_append,ih]
    cases x <;> rfl

theorem acceptance_flatten (xs : List (List (Outcome N (Accepted n)))) :
    addresses xs.flatten=(xs.map addresses).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatten_cons,List.map_cons,acceptance_append,ih]

private theorem exact_row {N n : ℕ} [NeZero N] (Q r : ℕ) (xs : Coefficients) (a : Accepted n)
    (found : SharedRootDrawCm.result (N:=N) (baseForm N n) Q r xs=.row a) : (a.Q,a.r)=(Q,r) := by
  unfold SharedRootDrawCm.result RoughInitializedSetupPacket.finish at found
  dsimp only at found
  cases h : PhysicalFieldSetup.run (N:=N) Q r (baseForm N n Q r) xs with
  | failed => rw [h] at found; cases found
  | factor d safe => rw [h] at found; cases found
  | row out =>
    rw [h] at found
    have eq := Outcome.row.inj found
    rw [←eq]

theorem constant {N n : ℕ} [NeZero N] (Q r : ℕ) (xs : List Coefficients) :
    ∀ a∈addresses (xs.map (SharedRootDrawCm.result (N:=N) (baseForm N n) Q r)),a=(Q,r) := by
  intro a found
  obtain ⟨field,mem,value⟩ := List.mem_map.mp found
  obtain ⟨out,fromRaw,tag⟩ := List.mem_filterMap.mp mem
  obtain ⟨bits,_,same⟩ := List.mem_map.mp fromRaw
  cases out with
  | failed => cases tag
  | factor d safe => cases tag
  | row field' =>
    have eq : field'=field := Option.some.inj tag
    subst field'
    exact value ▸ exact_row Q r bits field same

private theorem pool_size {α : Type} (slot : Reader α) (count : ℕ)
    {bits left : List Bool} {xs : List α}
    (read : (FreshAuxPaidPoolCm.pool slot count).read bits=some (xs,left)) : xs.length=count := by
  induction count generalizing bits left xs with
  | zero =>
    have eq : []=xs := congrArg Prod.fst (Option.some.inj read)
    simp [←eq]
  | succ count ih =>
    rw [FreshAuxPaidPoolCm.pool,Reader.execute_bind] at read
    cases head : slot.read bits with
    | none => simp [head] at read
    | some pair =>
      obtain ⟨a,rest⟩ := pair
      simp only [head,Reader.execute_bind] at read
      cases tail : (FreshAuxPaidPoolCm.pool slot count).read rest with
      | none => simp [tail] at read
      | some pair =>
        obtain ⟨next,suffix⟩ := pair
        simp only [tail,Reader.read] at read
        have eq : a::next=xs := congrArg Prod.fst (Option.some.inj read)
        rw [←eq,List.length_cons,ih tail]

inductive RawGroup (N M n count : ℕ) [NeZero N] : List (Outcome N (Accepted n))→Prop
  | empty {outs : List (Outcome N (Accepted n))} (none : accepted outs=[]) : RawGroup N M n count outs
  | live {Q r : ℕ} {bits tail : List Bool} {xs : List Coefficients}
      (ran : (group N M n count).read bits=some (some ((Q,r),xs),tail)) :
      RawGroup N M n count (xs.map (SharedRootDrawCm.result (N:=N) (baseForm N n) Q r))

theorem reached_block {N M n count : ℕ} [NeZero N] {outs : List (Outcome N (Accepted n))}
    (run : RawGroup N M n count outs) :
    (∃ a,∀ b∈addresses outs,b=a) ∧ (addresses outs).length≤count := by
  cases run with
  | empty none =>
    have absent : addresses outs=[] := by simp only [addresses,none,List.map_nil]
    rw [absent]
    exact ⟨⟨(0,0),fun b h=>by cases h⟩,Nat.zero_le _⟩
  | @live Q r bits tail xs ran =>
    obtain ⟨rest,chosen,draw⟩ := GroupedAuxReachedLawCm.raw_row ran
    have exactLength := pool_size _ _ draw
    refine ⟨⟨(Q,r),constant Q r xs⟩,?_⟩
    rw [addresses,List.length_map,←exactLength,←List.length_map (f:=SharedRootDrawCm.result (N:=N) (baseForm N n) Q r)]
    unfold accepted
    apply List.length_filterMap_le

theorem kept {N M n count : ℕ} [NeZero N] {gs : List (Group N)} (valid : Valid none gs)
    (blocks : List (List (Outcome N (Accepted n)))) (read : ∀ os∈blocks,RawGroup N M n count os)
    (chosen : ((joined gs).map (fun j=>address j.request)).Sublist (addresses blocks.flatten)) :
    gs.length≤blocks.length ∧ (joined gs).length≤blocks.length*count := by
  rw [acceptance_flatten] at chosen
  have same : ∀ ys∈blocks.map addresses,∃ a,∀ b∈ys,b=a := by
    intro ys mem
    obtain ⟨os,h,eq⟩ := List.mem_map.mp mem
    exact eq ▸ (reached_block (read os h)).1
  have lengths : ∀ ys∈blocks.map addresses,ys.length≤count := by
    intro ys mem
    obtain ⟨os,h,eq⟩ := List.mem_map.mp mem
    exact eq ▸ (reached_block (read os h)).2
  exact ⟨by simpa only [List.length_map] using NarrowGroupedStripCountCm.kept_runs valid (blocks.map addresses) same chosen,
    by simpa only [List.length_map] using NarrowGroupedStripCountCm.kept_fields gs (blocks.map addresses) count lengths chosen⟩

theorem kept_reverse {N M n count : ℕ} [NeZero N] {gs : List (Group N)} (valid : Valid none gs)
    (blocks : List (List (Outcome N (Accepted n)))) (read : ∀ os∈blocks,RawGroup N M n count os)
    (chosen : ((joined gs).map (fun j=>address j.request)).Sublist (addresses blocks.flatten.reverse)) :
    gs.length≤blocks.length ∧ (joined gs).length≤blocks.length*count := by
  let reversed := (blocks.map (fun os=>(addresses os).reverse)).reverse
  have ordered : addresses blocks.flatten.reverse=reversed.flatten := by
    rw [acceptance_reverse,acceptance_flatten,List.reverse_flatten,List.map_map]
    rfl
  rw [ordered] at chosen
  have properties : ∀ ys∈reversed, (∃ a,∀ b∈ys,b=a) ∧ ys.length≤count := by
    intro ys mem
    obtain ⟨os,actual,eq⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
    subst ys
    obtain ⟨⟨a,one⟩,size⟩ := reached_block (read os actual)
    exact ⟨⟨a,fun b h=>one b (List.mem_reverse.mp h)⟩,by simpa only [List.length_reverse] using size⟩
  have hg := NarrowGroupedStripCountCm.kept_runs valid reversed (fun _ hx=>(properties _ hx).1) chosen
  have hf := NarrowGroupedStripCountCm.kept_fields gs reversed count (fun _ hx=>(properties _ hx).2) chosen
  exact ⟨by simpa only [reversed,List.length_reverse,List.length_map] using hg,
    by simpa only [reversed,List.length_reverse,List.length_map] using hf⟩

end NarrowGroupedStripRawArchiveCm

#print axioms NarrowGroupedStripRawArchiveCm.reached_block
#print axioms NarrowGroupedStripRawArchiveCm.kept

#print axioms NarrowGroupedStripRawArchiveCm.kept_reverse
