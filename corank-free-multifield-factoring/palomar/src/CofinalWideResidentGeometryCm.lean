/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideDirectScheduleRateCm

@[expose] public section

/-! Physical space and report prices on the Wide row saved by setup. -/
noncomputable section
namespace CofinalWideResidentGeometryCm

open Filter BitTape BitYBackend BitXCode
open TreeIO (width)
open BitTape.Public (Field)
open WideAuxNumericScheduleCm (Rates mount)
open WideReachedContextCodecCm (Input)
open FifthOwnRationalPopulation (rationalCutoff)
open WideDirectDescentCm (area depth)

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 6200000

structure Reached (N : ℕ) where
  input : Input
  modulus : input.row.N = N

def resident {N : ℕ} (z : Reached N) : Field N :=
  z.modulus ▸ WideReachedResidentRowCm.resident z.input.rh z.input.grh z.input.row

def config {N : ℕ} (r : Rates) (z : Reached N) := mount r (resident z)
def levels {N : ℕ} (r : Rates) (z : Reached N) := WideDirectScheduleRateCm.room r N (resident z).d
def physical {N : ℕ} (r : Rates) (z : Reached N) := WideDirectResidentBoundCm.envelope r z.input (levels r z)
def reports {N : ℕ} (r : Rates) (z : Reached N) := WideDirectReportGeometryCm.payment r (resident z) (physical r z)
def room {N : ℕ} (r : Rates) (z : Reached N) (count : ℕ) :=
  physical r z+area (config r z) (physical r z) (depth (config r z))+
    z.input.row.occurrence.size+(z.input.row.ordinal+count).size+2

theorem physical_eq (r : Rates) {N : ℕ} (z : Reached N) :
    let c := config r z
    physical r z=3*N.size+1+(N.size^3+1)+width z.input.row.raw+
      (4*c.rational.size+2)+c.field.d+c.field.cost+c.field.size+
      c.field.S.height.size+c.field.S.base.size+c.field.S.tail.length+
      c.field.raw.size+c.field.alg.size+(Field.cand N).size+levels r z := by
  obtain ⟨x,same⟩ := z
  cases same
  rfl

theorem ready (r : Rates) {N : ℕ} (z : Reached N)
    (eligible : (WideReachedResidentRowCm.bad z.input.row).natAbs.size≤N.size^3+1)
    (big : ∀ R,(config r z).field.Active R → 16≤(config r z).field.S.height*R.width) :
    WideDirectCoefficientCm.Ready (config r z) (physical r z) := by
  obtain ⟨x,same⟩ := z
  cases same
  exact WideDirectResidentBoundCm.bound r x _ eligible
    (fun _ active=>WideDirectScheduleRateCm.fits r (WideReachedResidentRowCm.resident x.rh x.grh x.row) active) big

theorem original_ready (r : Rates) {N : ℕ} (z : Reached N)
    (h : WideDirectCoefficientCm.Ready (config r z) (physical r z)) :
    WideDirectCoefficientCm.Ready (WideDirectContextBlockCm.mounted r z.input) (physical r z) := by
  obtain ⟨x,same⟩ := z
  cases same
  exact h

theorem fits (r : Rates) {N p : ℕ} (z : Reached N) (bounded : p≤rationalCutoff N) :
    p.size≤physical r z := by
  have size := Nat.size_le_size bounded
  have eq := physical_eq r z
  unfold levels WideDirectScheduleRateCm.room at eq
  omega

variable {X : ℕ → Type}
variable (r : Rates) (z : ∀ N, X N → Reached N)

private theorem degree_rate : Rate 0 (fun N x => (resident (z N x)).d) := by
  apply (Rate.bits (X:=X)).mono
  exact Eventually.of_forall fun N x=>by
    obtain ⟨a,same⟩ := z N x
    cases same
    exact a.degree

private theorem cost_rate : Rate 0 (fun N x => (config r (z N x)).field.cost) := by
  have p := (degree_rate z).add (Rate.c 1)
  have fee := (p.left (((Rate.c 15).left p.size).add (.c 30))).add (.c 20)
  apply fee.mono
  exact Eventually.of_forall fun N x=>by
    obtain ⟨a,same⟩ := z N x
    cases same
    change WideReachedResidentRowCm.access a.row≤_
    exact le_rfl

private theorem base_rate (positive : (0:ℝ)<r.base) :
    Rate (r.base:ℝ) (fun N (_ : X N)=>WideAuxNumericScheduleCm.algebraicBase r N) :=
  RetimedMainFloorSharpRateCm.units_rate positive

private theorem raw_rate (positive : (0:ℝ)<r.base) :
    Rate (r.base:ℝ) (fun N x=>(config r (z N x)).field.raw) :=
  ((Rate.c 4096).left (Public.cand_rate.add Public.repeats_rate)).left (base_rate r positive)

private theorem alg_rate (positive : (0:ℝ)<r.base) :
    Rate (r.base:ℝ) (fun N x=>(config r (z N x)).field.alg) :=
  ((Rate.c 4096).left (base_rate r positive)).right Public.repeats_rate

theorem physical_rate (positive : (0:ℝ)<r.base)
    (archive : Rate 0 (fun N x=>width (z N x).input.row.raw))
    (coefficient : Rate 0 (fun N x=>(z N x).input.row.B))
    (height : Rate 0 (fun N x=>(z N x).input.row.height.size))
    (rational : Rate 0 (fun N x=>(config r (z N x)).rational.size))
    (schedule : Rate 0 (fun N x=>levels r (z N x))) :
    Rate 0 (fun N x=>physical r (z N x)) := by
  let c := Rate.c (X:=X)
  have bits := Rate.bits (X:=X)
  have degree : Rate 0 (fun N x=>(config r (z N x)).field.d) := degree_rate z
  have base : Rate 0 (fun N x=>(config r (z N x)).field.S.base.size) := (base_rate (X:=X) r positive).size
  have coeff : Rate 0 (fun N x=>(config r (z N x)).field.size) := by
    apply coefficient.mono
    exact Eventually.of_forall fun N x=>by
      obtain ⟨a,same⟩ := z N x
      cases same
      exact le_rfl
  have high : Rate 0 (fun N x=>(config r (z N x)).field.S.height.size) := by
    apply height.mono
    exact Eventually.of_forall fun N x=>by
      obtain ⟨a,same⟩ := z N x
      cases same
      exact le_rfl
  have tail : Rate 0 (fun N x=>(config r (z N x)).field.S.tail.length) := by
    apply (c 26).mono
    exact Eventually.of_forall fun N x=>by
      have h := WideAuxNumericScheduleCm.depth r (resident (z N x))
      change (config r (z N x)).field.S.tail.length+1=26 at h
      omega
  have start := (((c 3).left bits).add (c 1)).add ((bits.pow 3).add (c 1))
  have payload := (((start.add archive).add (((c 4).left rational).add (c 2))).add degree).add (cost_rate r z)
  have numbers := (((((payload.add coeff).add high).add base).add tail).add (raw_rate r z positive).size).add
    (alg_rate r z positive).size
  have total := (numbers.add (Public.cand_rate (X:=X)).size).add schedule
  exact total.mono (Eventually.of_forall fun N x=>(physical_eq r (z N x)).le)

theorem room_rate {a : ℝ} (count : Cost X)
    (W : Rate 0 (fun N x=>physical r (z N x)))
    (rational : Rate 0 (fun N x=>(config r (z N x)).rational.size))
    (occ : Rate 0 (fun N x=>(z N x).input.row.occurrence.size))
    (ord : Rate 0 (fun N x=>(z N x).input.row.ordinal.size))
    (keys : Rate a count) : Rate 0 (fun N x=>room r (z N x) (count N x)) := by
  let c := Rate.c (X:=X)
  have actual : Rate 0 (fun N x=>area (config r (z N x)) (physical r (z N x)) (depth (config r (z N x)))) := by
    apply (WideDirectPriceRateCm.area_rate (cfg:=fun N x=>config r (z N x)) W rational 26).mono
    exact Eventually.of_forall fun N x=>by
      have h : depth (config r (z N x))=26 := WideAuxNumericScheduleCm.depth r (resident (z N x))
      rw [h]
  have ordinal : Rate 0 (fun N x=>((z N x).input.row.ordinal+count N x).size) := by
    apply ((ord.add keys.size).add (c 1)).mono
    exact Eventually.of_forall fun N x=>by
      have h := BitYArithmetic.size_add (z N x).input.row.ordinal (count N x)
      omega
  exact ((((W.add actual).add occ).add ordinal).add (c 2))

end CofinalWideResidentGeometryCm

#print axioms CofinalWideResidentGeometryCm.ready
#print axioms CofinalWideResidentGeometryCm.physical_rate
#print axioms CofinalWideResidentGeometryCm.room_rate
