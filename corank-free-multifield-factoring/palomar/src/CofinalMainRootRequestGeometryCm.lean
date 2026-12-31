/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalActualMainRootDebitCm
public import MainTenSourceCleanCm
public import Wave3GMainRetimedSmoothTail
public import MainTenSourcePoolGeometryCm
public import RetimedMainTagAgreementCm

@[expose] public section

/-! Read the lattice and norm counts on the actual root request installed
from the measured Main field and its selected prime. -/
noncomputable section
namespace CofinalMainRootRequestGeometryCm

open BitTape Filter Real IntegerInputScales
open BitTape.Private.Entry (Setting)
open BitYSource.Rank (Request)
open FieldIncidences (Point)
open Wave3GPrivateTenMask (Mask represented)
open Wave3GPrivateTenBoxes (Bin)
open KalaiClassLaw (Reduced)
open FifthIncoming (fieldPrimes offsets sourcePrimes sourcePrimeData fieldPrimeData)
open FifthOwnRationalPopulation (rationalCutoff reference mesh points)
open MainHybridReaderCm (withChild branch)
open RetimedMainCallbackCm (routes)
open Wave3GMainRoute10 (route10)
open MainRoutedSchedule (levelBits)
open Wave3GPrivateTenMainInputs (degree fieldHeight width base)
open LatePrivateCutoffs (units units_limit)
open MainTenSourceGateCm (rational ordinary)
open CofinalActualMainRootDebitCm (Shape)
open OriginalMainScalarObservation (scalarConstant)
open scoped Classical Polynomial Topology

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 7200000

def request {N k : ℕ} (B : ℚ) (a : Setting k N) (p : ℕ) : Request N :=
  let c := MainRetimedMarkedReserveCm.plan N B
  withChild (c.first a p) (branch c a false N.size.size (routes (c.tag p)))

def tag (N : ℕ) (B : ℚ) (p : ℕ) : Fin 10 := (MainRetimedMarkedReserveCm.plan N B).tag p

def rootWidth (N : ℕ) (B : ℚ) (p : ℕ) :=
  width N B (levelBits N (route10 (tag N B p)))

def rootCutoff (N : ℕ) (B : ℚ) (p : ℕ) :=
  2^levelBits N (route10 (tag N B p)+1)

def rootSlope {N k : ℕ} (B : ℚ) (a : Setting k N) (p : ℕ) : ZMod (request B a p).s.q :=
  BitPrivateTopInput.slope p a.s.Q a.s.r

theorem coordinates {N k : ℕ} (B : ℚ) (a : Setting k N) (p : ℕ) :
    let r := request B a p
    r.s.q=p ∧ r.params.p=p ∧ r.s.M=fieldHeight N ∧ r.s.V=rootWidth N B p ∧
    r.s.Q=a.s.Q ∧ r.s.r=a.s.r ∧ r.params.y=rationalCutoff N ∧ r.params.Y=rootCutoff N B p ∧
    r.params.base=2^base N B ∧ r.params.room=N.size+1 ∧
    r.s.slope=(rootSlope B a p).val := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rational_eq {N k : ℕ} (B : ℚ) (a : Setting k N) (p : ℕ) :
    rational (request B a p) =
      points (rationalCutoff N) (fieldHeight N) (rootWidth N B p) p a.s.Q a.s.r := by rfl

/-- The same coefficients used by the resident root are the completed
field sample used by the ordinary analytic count. -/
theorem ordinary_eq {N k : ℕ} (B : ℚ) (a : Setting k N) (p : ℕ)
    (complete : a.s.xs = VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (a.s.n+2) a.s.xs)) :
    ordinary (request B a p) =
      Wave3GMainRetimedIncidence.ordinaryPoints a.s.n (rationalCutoff N) (rootCutoff N B p)
        (fieldHeight N) (rootWidth N B p) p a.s.Q a.s.r a.s.f a.s.xs := by
  exact MainTenSourceCleanCm.exactOrdinary (request B a p) (n:=a.s.n)
    rfl a.s.f a.s.xs rfl complete

theorem base_small {B : ℚ} (positive : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop, 8≤2^base N B := by
  have unitsPos : ∀ N, 0<units B N := fun _ => Nat.pow_pos (by decide)
  have half : 0<(B:ℝ)/2 := half_pos positive
  filter_upwards [BitYCutoff.lower unitsPos (units_limit positive)
    (show (B:ℝ)/2 < B by linarith only [positive]),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log 8/((B:ℝ)/2))] with N lower h
  have exponent : log 8 ≤ ((B:ℝ)/2)*H N := by
    simpa only [mul_comm] using (div_le_iff₀ half).mp h
  have eight : (8:ℝ)≤units B N := by
    calc
      _ = exp (log 8) := (exp_log (by norm_num : (0:ℝ)<8)).symm
      _ ≤ _ := (exp_le_exp.mpr exponent).trans lower
  have baseEq : 2^base N B=units B N := by
    unfold base units
    rw [Nat.size_pow,Nat.add_sub_cancel]
  rw [baseEq]
  exact_mod_cast eight

theorem shape {N k : ℕ} (B : ℚ) (a : Setting k N) {p : ℕ} (positive : 0<N)
    (prime : p.Prime) (resident : MainHybridParityCm.Geometry a) (below : p<a.s.Q)
    (box : 16≤fieldHeight N*rootWidth N B p) (floor : 8≤2^base N B)
    (fit : rootCutoff N B p≤rootWidth N B p/2) :
    Shape (request B a p) (rootSlope B a p) :=
  ⟨positive,rfl,prime,below,rfl,rfl,resident.Q,resident.r,box,floor,rfl,fit⟩

/-- A represented private input supplies the same source tag as the
native selector and the exact original rational prime interval. -/
theorem measured_tag {B : ℚ} (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ (mask : Mask N) (row : Reduced N), row∈represented mask →
      ∀ p : ℕ, p.Prime → p∣row.a →
        ∃ i : Bin N, tag N B p=i.1 ∧
          p∈sourcePrimes (2^(i.2.val-1)) ∧
          rationalCutoff N≤2^(i.2.val-1) ∧
          p≤2^levelBits N (route10 (tag N B p)) ∧ ¬mask i p := by
  filter_upwards [Wave3GPrivateTenDescendants.factor_tag,MainTenSourcePoolGeometryCm.ranges hi,
    eventually_gt_atTop (0:ℕ)] with N selected ranges positive
  intro mask row representedRow p prime factor
  obtain ⟨i, actual, interval, clear, _⟩ := selected mask row representedRow p prime factor
  have selectedTag : tag N B p=i.1 := by
    change RetimedMainTagCm.tag N p=i.1
    rw [RetimedMainTagAgreementCm.tag_eq positive prime, ←actual]
  have mem : p∈sourcePrimes (2^(i.2.val-1)) := interval
  obtain ⟨enough, cap, _⟩ := ranges i.1 i.2.val i.2.property
  refine ⟨i,selectedTag,mem,enough,?_,clear⟩
  rw [selectedTag]
  exact (cap p mem).1

def rationalDensity (N : ℕ) : ℝ := (1/1024:ℝ)*exp (-((6/10000:ℝ)*H N))
def algebraicDensity (N : ℕ) : ℝ := scalarConstant (1/512)*exp (-((333/1000:ℝ)*H N))

def centre {N k : ℕ} (B : ℚ) (a : Setting k N) (p : ℕ) : ℝ :=
  Wave3GMainRetimedSmoothTail.centre N a.s.n (rationalCutoff N) (rootCutoff N B p)
    (fieldHeight N) (rootWidth N B p) p a.s.Q a.s.r B a.s.f

end CofinalMainRootRequestGeometryCm

#print axioms CofinalMainRootRequestGeometryCm.coordinates
#print axioms CofinalMainRootRequestGeometryCm.ordinary_eq
#print axioms CofinalMainRootRequestGeometryCm.measured_tag
