/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideEnumeratedReachedPrefixCm
public import WideDirectFixedClockCm
public import Batteries.Tactic.OpenPrivate
import all WideEnumeratedContextCodecCm

@[expose] public section

/-! Charge the literal plan decoding and numerical context compiler
for one fixed cofinal plan across variable input sizes. -/
noncomputable section
namespace WideEnumeratedContextCostCm

open Filter BitTape BitXCode
open TreeIO (width)
open BitYBackend (Rate Cost)
open WideAuxNumericScheduleCm (Rates)
open private shape from WideEnumeratedContextCodecCm

set_option maxRecDepth 28000
set_option maxHeartbeats 5700000

variable {X : ℕ→Type}

private theorem bill_zero (p : T) (a b : ∀ N,X N→T) (n : Cost X)
    (ar : Rate 0 (fun N i=>width (a N i))) (br : Rate 0 (fun N i=>width (b N i)))
    (nr : Rate 0 n) :
    Rate 0 (fun N i=>TreeIO.bill p (a N i) (b N i) true (n N i)) := by
  apply ((((ar.add br).add nr).add (Rate.c 2)).pow (TreeIO.each p).choose).mono
  exact Eventually.of_forall fun N i=>(Nat.le_add_right _ 2).trans
    ((TreeIO.each p).choose_spec (a N i) (b N i) true (n N i))

theorem output_width (r : Rates) (x : ∀ N,X N→WideReachedContextCodecCm.Input)
    {W : Cost X} (physical : Rate 0 W)
    (occ : Rate 0 (fun N i=>(x N i).row.occurrence.size))
    (ord : Rate 0 (fun N i=>(x N i).row.ordinal.size))
    (fits : ∀ᶠ N : ℕ in atTop,∀ i,(WideDirectContextBlockCm.mounted r (x N i)).field.Bound (W N i)) :
    Rate 0 (fun N i=>width (WideReachedContextCodecCm.output r (x N i))) := by
  let four := Rate.c (X:=X) 4
  apply (((Public.span_rate physical).add (four.left occ)).add (four.left ord)).mono ?_
  exact fits.mono fun N bounded i=>by
    let f := (WideDirectContextBlockCm.mounted r (x N i)).field
    have body := Public.Field.data_width (bounded i) (List.suffix_refl (f.S.first::f.S.tail))
    change width (f.data (f.S.first::f.S.tail)) ≤ _ at body
    have a := BitTape.Genus.width_num (x N i).row.occurrence
    have b := BitTape.Genus.width_num (x N i).row.ordinal
    change width (.pair (num (x N i).row.ordinal) (.pair (num (x N i).row.occurrence) (f.data (f.S.first::f.S.tail))))≤_
    simp only [TreeIO.pair_width]
    unfold Public.Field.span
    omega

theorem formatter (r : Rates) (x : ∀ N,X N→WideReachedContextCodecCm.Input)
    (before : Rate 0 (fun N i=>width (WideReachedContextCodecCm.input (x N i))))
    (after : Rate 0 (fun N i=>width (WideReachedContextCodecCm.output r (x N i)))) :
    Rate 0 (fun N i=>
      let data : WideEnumeratedContextCodecCm.Input := ⟨x N i,r⟩
      TreeIO.bill WideEnumeratedContextCodecCm.program (WideEnumeratedContextCodecCm.input data)
        (WideEnumeratedContextCodecCm.output data) true (WideEnumeratedContextCodecCm.fare data)) := by
  let data (N : ℕ) (i : X N) : WideEnumeratedContextCodecCm.Input := ⟨x N i,r⟩
  have inp : Rate 0 (fun N i=>width (WideEnumeratedContextCodecCm.input (data N i))) := by
    simpa only [WideEnumeratedContextCodecCm.input,data,TreeIO.pair_width] using
      (before.add (Rate.c (width (WideEnumeratedContextPlanCm.table r).tree))).add (Rate.c 1)
  have room : Rate 0 (fun N i=>WideEnumeratedContextCodecCm.room (data N i)) :=
    inp.add (Rate.c (WideEnumeratedContextCodecCm.tableMass (WideEnumeratedContextPlanCm.table r)))
  have work : Rate 0 (fun N i=>WideEnumeratedContextCodecCm.fare (data N i)) :=
    ((room.add (Rate.c 2)).pow (BitYSeed.exp shape)).add (Rate.c 2)
  exact bill_zero WideEnumeratedContextCodecCm.program
    (fun N i=>WideEnumeratedContextCodecCm.input (data N i))
    (fun N i=>WideEnumeratedContextCodecCm.output (data N i))
    (fun N i=>WideEnumeratedContextCodecCm.fare (data N i)) inp after work

theorem selection (r : Rates) (q : ∀ N,X N→ProbePlanNumbersCm.Query) (literal : T)
    (same : ∀ N i,(q N i).N=N)
    (fixed : ∀ N i,PlannedCompactSetupCm.schedulePlan (WideEnumeratedContextPlanCm.attach (q N i) r)=literal) :
    Rate 0 (fun N i=>TreeIO.bill WideEnumeratedContextPlanCm.getProgram
      (ProbePlanNumbersCm.saved (WideEnumeratedContextPlanCm.attach (q N i) r))
      (WideEnumeratedContextPlanCm.table r).tree true 12) := by
  let bytes (N : ℕ) (i : X N) := ProbePlanNumbersCm.saved (WideEnumeratedContextPlanCm.attach (q N i) r)
  have w : Rate 0 (fun N i=>width (bytes N i)) := by
    let planWidth := width literal
    refine ((((Rate.c 4).left Rate.bits).add (Rate.c planWidth)).add (Rate.c 2)).mono ?_
    exact Eventually.of_forall fun N i=>by
      change width (.pair (num (q N i).N)
        (PlannedCompactSetupCm.schedulePlan (WideEnumeratedContextPlanCm.attach (q N i) r)))≤_
      rw [TreeIO.pair_width,fixed,same]
      have bound := Genus.width_num N
      unfold planWidth
      omega
  exact bill_zero WideEnumeratedContextPlanCm.getProgram bytes
    (fun _ _=>(WideEnumeratedContextPlanCm.table r).tree) (fun _ _=>12) w (Rate.c _) (Rate.c 12)

end WideEnumeratedContextCostCm

#print axioms WideEnumeratedContextCostCm.formatter
#print axioms WideEnumeratedContextCostCm.selection
