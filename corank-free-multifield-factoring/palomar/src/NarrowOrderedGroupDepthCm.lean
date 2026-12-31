/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOrderedGroupReaderCm
public import NarrowGroupWireFareCm
public import RelaxedTerminalReaderCm
public import SmallFactorStreamedGuarantee
public import Batteries.Tactic.OpenPrivate
import all RelaxedTerminalReaderCm
import all SmallFactorStreamedGuarantee
import all NarrowGroupWireFareCm

@[expose] public section

/-! The actual grouped native charge pays for the longest path of the
exact analytical reader. The same finite bound therefore gives a
completed physical queue on any covered word of sufficient length. -/
noncomputable section
namespace NarrowOrderedGroupDepthCm

open BitTape BitXCode
open NarrowAddressRunsCm (Group joined requests)
open NarrowGroupWireFareCm (inputRoom headerRoom seedFare)
open NarrowPaidGroupCensusCm (Actual)
open NarrowOrderedGroupReaderCm (Plan reader)
open NarrowRationalCarrierWidthCm (room)
open NarrowActualCensusChargesCm (perField)
open private deepest drawLength from RelaxedTerminalReaderCm

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 7200000

def fixed (N L C cap : ℕ) :=
  6*inputRoom L C+seedFare L C+headerRoom L C+cap*room N L+50

theorem control_split (N L C cap fields : ℕ) :
    NarrowGroupWireFareCm.control N L C cap fields=fixed N L C cap+fields*(6*(L+1)) := by
  unfold NarrowGroupWireFareCm.control fixed
  ring

theorem wire_bound {N : ℕ} {entry : T} {bulk : Bool} {cap L C rawRoom wire : ℕ}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {gs : List (Group N)}
    {out : List Cell} {w : Stream} {bits : List Bool}
    (seen : Actual entry bulk cap L C rawRoom rh grh gs out w bits wire) :
    wire ≤ gs.length*fixed N L C cap+(joined gs).length*(6*(L+1)) := by
  induction seen with
  | done w => simp [joined]
  | @next g gs ys out w first last later wire head raw tail ih =>
    have opening := NarrowGroupWireFareCm.opening_bound head (requests cap gs)
    rw [control_split] at opening
    have count : g.raw.length=g.jobs.length := List.length_map _
    rw [count] at opening
    simp only [joined,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul] at ih ⊢
    omega

def allowance (entry : T) (bulk : Bool) (N L C cap rawRoom groups fields : ℕ) :=
  groups*(rawRoom*(NarrowRationalCallbackFareCm.fare entry bulk N L C+2))+
  (groups*fixed N L C cap+fields*(6*(L+1)))+
  fields*perField cap (room N L) L (NarrowUniformCarrierFareCm.fare entry N L (room N L))+1

variable {N : ℕ} {entry : T} {bulk : Bool} {cap L C rawRoom : ℕ}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

theorem mounted {plans : List (@Plan N entry cap L C rawRoom)} {prior out : List Cell}
    {word tail : List Bool} {w : Stream}
    (covered : Draw.Covers w 0 word) (hit : (reader rh grh bulk plans).read word=some (out,tail)) :
    ∃ used work,word=used++tail ∧
      (NarrowGroupQueueCm.block entry bulk).Exec
        (NarrowGroupQueueCm.start (requests cap (plans.map Plan.group)) prior)
        (NarrowGroupQueueCm.start [] (out++prior)) used work ∧ Draw.Covers w 0 used ∧
      work ≤ allowance entry bulk N L C cap rawRoom plans.length (joined (plans.map Plan.group)).length := by
  obtain ⟨used,wire,eq,seen⟩ := NarrowOrderedGroupReaderCm.reached covered hit
  obtain ⟨work,ran,fair,bill⟩ := NarrowPaidGroupCensusCm.reached (prior:=prior) seen
  have doors := wire_bound seen
  simp only [List.length_map] at bill doors
  refine ⟨used,work+1,eq,ran,fair,?_⟩
  unfold allowance
  omega

private theorem covers_of_get (w : Stream) (l : List Bool) (p : ℕ)
    (h : ∀ i (hi : i < l.length),w (p+i)=l[i]) : Draw.Covers w p l := by
  induction l generalizing p with
  | nil => exact True.intro
  | cons b bs ih =>
    refine ⟨h 0 (by simp),ih (p+1) ?_⟩
    intro i hi
    have e : p+1+i=p+(i+1) := by omega
    rw [e]
    exact h (i+1) (by simp only [List.length_cons]; omega)

private theorem extend (bits : List Bool) : ∃ w : Stream,Draw.Covers w 0 bits := by
  let w : Stream := fun i=>if h : i<bits.length then bits[i] else false
  refine ⟨w,covers_of_get w bits 0 ?_⟩
  intro i hi
  simp [w,hi]

theorem depth_bound (plans : List (@Plan N entry cap L C rawRoom)) :
    (reader rh grh bulk plans).depth≤
      allowance entry bulk N L C cap rawRoom plans.length (joined (plans.map Plan.group)).length := by
  obtain ⟨word,out,len,read⟩ := deepest (reader rh grh bulk plans)
  obtain ⟨w,covered⟩ := extend word
  obtain ⟨used,work,eq,ran,fair,bill⟩ := mounted (prior:=[]) covered read
  have bounds := drawLength ran
  rw [List.append_nil] at eq
  rw [←len,eq]
  exact bounds.trans bill

theorem complete (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {plans : List (@Plan N entry cap L C rawRoom)} {prior : List Cell}
    {word : List Bool} {w : Stream}
    (covered : Draw.Covers w 0 word)
    (fit : allowance entry bulk N L C cap rawRoom plans.length (joined (plans.map Plan.group)).length ≤ word.length) :
    ∃ out tail used work,word=used++tail ∧
      (NarrowGroupQueueCm.block entry bulk).Exec
        (NarrowGroupQueueCm.start (requests cap (plans.map Plan.group)) prior)
        (NarrowGroupQueueCm.start [] (out++prior)) used work ∧ Draw.Covers w 0 used ∧
      work ≤ allowance entry bulk N L C cap rawRoom plans.length (joined (plans.map Plan.group)).length := by
  have enough : (reader rh grh bulk plans).depth ≤ word.length :=
    (depth_bound (rh:=rh) (grh:=grh) (bulk:=bulk) plans).trans fit
  obtain ⟨out,tail,read⟩ := SmallFactorStreamedGuarantee.reads (reader rh grh bulk plans) word enough
  obtain ⟨used,work,eq,ran,fair,bill⟩ := mounted (prior:=prior) covered read
  exact ⟨out,tail,used,work,eq,ran,fair,bill⟩

end NarrowOrderedGroupDepthCm

#print axioms NarrowOrderedGroupDepthCm.wire_bound
#print axioms NarrowOrderedGroupDepthCm.depth_bound
#print axioms NarrowOrderedGroupDepthCm.complete
