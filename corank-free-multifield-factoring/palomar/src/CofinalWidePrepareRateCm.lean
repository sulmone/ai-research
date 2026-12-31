/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideEnumeratedContextCostCm
public import Batteries.Tactic.OpenPrivate
import all WideEnumeratedContextCostCm

@[expose] public section

/-! Pay the actual WideEnumeratedReachedPrefix preparation, including
its reached resident-row normalization and all physical copies. -/
noncomputable section
namespace CofinalWidePrepareRateCm

open BitTape BitXCode BitYBackend Filter
open TreeIO (width tape)
open BitTape.Private.Source (width_left)
open WideAuxNumericScheduleCm (Rates)
open WideReachedContextCodecCm (Input)
open private bill_zero from WideEnumeratedContextCostCm

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 6800000

variable {X : ℕ → Type}

private theorem num_rate {n : Cost X} (size : Rate 0 (fun N x => (n N x).size)) :
    Rate 0 (fun N x => width (num (n N x))) :=
  (((Rate.c 4).left size).add (.c 1)).mono (Eventually.of_forall fun _ _ => Genus.width_num _)

private theorem pair_rate {l r : ∀ N, X N → T}
    (left : Rate 0 (fun N x => width (l N x))) (right : Rate 0 (fun N x => width (r N x))) :
    Rate 0 (fun N x => width (.pair (l N x) (r N x))) := by
  simpa only [TreeIO.pair_width] using ((left.add right).add (.c 1))

private theorem resident_width (r : Rates) (x : ∀ N, X N → Input) (W : Cost X)
    (physical : Rate 0 W)
    (occ : Rate 0 (fun N z => (x N z).row.occurrence.size))
    (ord : Rate 0 (fun N z => (x N z).row.ordinal.size))
    (bounded : ∀ᶠ N : ℕ in atTop, ∀ z, (WideDirectContextBlockCm.mounted r (x N z)).field.Bound (W N z)) :
    Rate 0 (fun N z => width (WideReachedContextCodecCm.input (x N z))) := by
  let scene := ((Rate.c 32).left physical).add (.c 40)
  have envelope := (((Rate.c 4).left ord).add ((Rate.c 4).left occ)).add scene
  apply envelope.mono
  filter_upwards [bounded] with N bounds
  intro z
  let row := (x N z).row
  let f := WideReachedResidentRowCm.resident (x N z).rh (x N z).grh row
  let mounted := (WideDirectContextBlockCm.mounted r (x N z)).field
  have h : mounted.Bound (W N z) := bounds z
  have modulus := Genus.width_num row.N
  have degree := Genus.width_num f.d
  have q := Genus.width_num f.Q
  have slope := Genus.width_num f.r
  have bad := BitTape.Private.Class.width_int f.bad
  have height := Genus.width_num f.S.height
  have occSize := Genus.width_num (x N z).row.occurrence
  have ordSize := Genus.width_num (x N z).row.ordinal
  change width (.pair (num (x N z).row.ordinal) (.pair (num (x N z).row.occurrence)
    (.pair f.payload (num f.S.height)))) ≤ _
  have wN : row.N.size ≤ W N z := h.bits
  have wD : f.d.size ≤ W N z := (BitTape.Public.Field.size_self f.d).trans h.deg
  have wK : width f.key ≤ W N z :=
    (width_left mounted.key).trans h.key
  have wQ : f.Q.size ≤ W N z := h.Q
  have wR : f.r.size ≤ W N z := h.r
  have wB : f.bad.natAbs.size ≤ W N z := h.bad
  have wH : f.S.height.size ≤ W N z := h.height
  simp only [BitTape.Public.Field.payload,TreeIO.pair_width]
  omega

private theorem row_fee (r : Rates) (x : ∀ N, X N → Input) (seed : ∀ N, X N → T) (W : Cost X)
    (same : ∀ N z,(x N z).row.N = N)
    (physical : Rate 0 W)
    (archive : Rate 0 (fun N z=>width (x N z).row.raw))
    (geometry : Rate 0 (fun N z=>width (WideDirectContextBlockCm.payload (x N z) (seed N z))))
    (occ : Rate 0 (fun N z=>(x N z).row.occurrence.size))
    (ord : Rate 0 (fun N z=>(x N z).row.ordinal.size))
    (bounded : ∀ᶠ N : ℕ in atTop, ∀ z,(WideDirectContextBlockCm.mounted r (x N z)).field.Bound (W N z)) :
    Rate 0 (fun N z=>WideEnumeratedContextWireCm.rowFee (x N z) (seed N z)) := by
  let c := Rate.c (X:=X)
  have bits : Rate 0 (fun N z=>(x N z).row.N.size) := by simpa only [same] using (Rate.bits (X:=X))
  have degree : Rate 0 (fun N z=>(x N z).row.n) :=
    bits.mono (Eventually.of_forall fun N z=>(Nat.le_add_right _ _).trans (x N z).degree)
  have height : Rate 0 (fun N z=>(x N z).row.height.size) :=
    physical.mono (bounded.mono fun N h z=>(h z).height)
  have coefficient : Rate 0 (fun N z=>(x N z).row.B) :=
    physical.mono (bounded.mono fun N h z=>(h z).coeff)
  have stamps : Rate 0 (fun N z=>width (WideReachedResidentRowCm.stamps (x N z).row)) :=
    pair_rate (num_rate occ) (num_rate ord)
  have entry : Rate 0 (fun N z=>width (WideReachedResidentRowCm.entry (x N z).row)) :=
    pair_rate archive (c (width .nil))
  have initial : Rate 0 (fun N z=>width (WideDirectContextBlockCm.input (x N z) (seed N z))) :=
    pair_rate geometry (pair_rate entry stamps)
  have numeric : Rate 0 (fun N z=>width (WideReachedResidentRowCm.geometry (x N z).row)) :=
    pair_rate (num_rate bits) (pair_rate (num_rate degree.size) (pair_rate (num_rate height) (c (width (num 1)))))
  have resident : Rate 0 (fun N z=>width (WideReachedResidentRowCm.input (x N z).row)) :=
    pair_rate numeric (pair_rate entry stamps)
  have decoded := resident_width r x W physical occ ord bounded
  have packRate := ((((c 3).left stamps).add ((c 5).left entry)).add ((c 5).left geometry)).add (c 40)
  have pack : Rate 0 (fun N z=>WideDirectContextWireCm.packFee (x N z) (seed N z)) :=
    packRate.mono (Eventually.of_forall fun N z=>by
      dsimp only [WideDirectContextWireCm.packFee]
      simp only [TreeIO.tape_len]
      omega)
  have normalize := bill_zero WideDirectContextBlockCm.normalize
    (fun N z=>WideDirectContextBlockCm.input (x N z) (seed N z))
    (fun N z=>WideReachedResidentRowCm.input (x N z).row) (fun _ _=>50) initial resident (c 50)
  have probeBits : Rate 0 (fun N z=>(LateUniformProbeFamily.width (x N z).row.N).size) := by
    simpa only [LateUniformProbeFamily.width,Nat.size_pow] using (((c 2).left bits).add (c 1))
  have loaded := degree.add (c 3)
  have access : Rate 0 (fun N z=>WideReachedResidentRowCm.access (x N z).row) :=
    ((loaded.left (((c 15).left loaded.size).add (c 30))).add (c 20))
  have work : Rate 0 (fun N z=>WideReachedResidentRowCm.fee (x N z).row) :=
    ((((bits.add (c 2)).pow (BitYSeed.exp BitYFamily.widthFast)).add
      ((((((bits.add degree).add probeBits).add coefficient).add access).add (c 2)).pow BitYMetadata.exponent)).add
        ((c 70).left degree.size)).add (c 250)
  have compile := bill_zero WideReachedResidentRowCm.program
    (fun N z=>WideReachedResidentRowCm.input (x N z).row)
    (fun N z=>WideReachedContextCodecCm.input (x N z)) (fun N z=>WideReachedResidentRowCm.fee (x N z).row)
    resident decoded work
  exact ((((pack.add (c 1)).add normalize).add (c 1)).add compile)

theorem prepare_rate (r : Rates) (q : ∀ N, X N → ProbePlanNumbersCm.Query)
    (x : ∀ N, X N → Input) (seed : ∀ N, X N → T) (W : Cost X) (literal : T)
    (sameQuery : ∀ N z,(q N z).N = N) (sameRow : ∀ N z,(x N z).row.N = N)
    (fixed : ∀ N z,PlannedCompactSetupCm.schedulePlan (WideEnumeratedContextPlanCm.attach (q N z) r) = literal)
    (physical : Rate 0 W)
    (archive : Rate 0 (fun N z=>width (x N z).row.raw))
    (geometry : Rate 0 (fun N z=>width (WideDirectContextBlockCm.payload (x N z) (seed N z))))
    (occ : Rate 0 (fun N z=>(x N z).row.occurrence.size))
    (ord : Rate 0 (fun N z=>(x N z).row.ordinal.size))
    (bounded : ∀ᶠ N : ℕ in atTop, ∀ z,(WideDirectContextBlockCm.mounted r (x N z)).field.Bound (W N z)) :
    Rate 0 (fun N z=>WideEnumeratedReachedPrefixCm.prepareFee r (q N z) (x N z) (seed N z)) := by
  let c := Rate.c (X:=X)
  have original := resident_width r x W physical occ ord bounded
  have compiled := WideEnumeratedContextCostCm.output_width r x physical occ ord bounded
  have formatter := WideEnumeratedContextCostCm.formatter r x original compiled
  have select := WideEnumeratedContextCostCm.selection r q literal sameQuery fixed
  have row := row_fee r x seed W sameRow physical archive geometry occ ord bounded
  have saved : Rate 0 (fun N z=>(WideEnumeratedContextWireCm.saved (q N z) r).length) := by
    apply ((((c 4).left Rate.bits).add (c (width literal))).add (c 2)).mono
    exact Eventually.of_forall fun N z=>by
      have b := Genus.width_num N
      change (tape (.pair (num (q N z).N)
        (PlannedCompactSetupCm.schedulePlan (WideEnumeratedContextPlanCm.attach (q N z) r)))).length ≤ _
      simp only [TreeIO.tape_len,TreeIO.pair_width,sameQuery,fixed]
      omega
  have sum := (((((((row.add select).add formatter).add ((c 3).left saved)).add ((c 6).left original)).add
    (c (4*width (WideEnumeratedContextPlanCm.table r).tree))).add ((c 3).left compiled)).add (c 25))
  apply sum.mono
  exact Eventually.of_forall fun N z=>by
    dsimp only [WideEnumeratedReachedPrefixCm.prepareFee,WideEnumeratedContextWireCm.fee]
    simp only [List.length_append,TreeIO.tape_len]
    omega

end CofinalWidePrepareRateCm

#print axioms CofinalWidePrepareRateCm.prepare_rate
