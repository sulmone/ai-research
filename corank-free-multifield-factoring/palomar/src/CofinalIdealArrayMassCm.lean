/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalIdealGenusFloorCm
public import ReachedTenArrayCleanCm

@[expose] public section

/-! Express the checked clean-field floor on the ideal plan's exact
shared class, raw class array and finite public word. -/
noncomputable section
namespace CofinalIdealArrayMassCm

open FiniteExpectation Filter Real IntegerInputScales
open CofinalIdealGenusFloorCm (admitted admitted_mass uniformWords completed_uniform)
open CofinalIdealWinningFloorCm (Word)
open KalaiClassLaw (cap)
open KalaiCompositeRow (Classes)
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenReachedArray64 (hit)
open KalaiPhysicalPrivateRow (physicalEventMass)
open PrivateVirtualUniform (prob)
open scoped Classical

set_option maxRecDepth 31000
set_option maxHeartbeats 5500000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

theorem mean_eq {ι Ω : Type*} [Fintype ι] {k : ℕ} (hK : cap (u*v)≤2^k)
    (P : Law Ω) (event : Ω→(ι→Classes u v)→Prop) :
    P.mean (fun word=>physicalEventMass (u:=u) (v:=v) hK (event word)) =
      P.mean (fun word=>prob (event word)) :=
  P.congr (fun word _=>completed_uniform (u:=u) (v:=v) hK (event word))

end CofinalIdealArrayMassCm

#print axioms CofinalIdealArrayMassCm.mean_eq
