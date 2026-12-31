/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainSignedMountCm
public import NumericFullPrivateTraceCm
public import Batteries.Tactic.OpenPrivate
import all NumericFullPrivateTraceCm

@[expose] public section

/-! The rows consumed by the native Main mount come from the actual
ten-screen trace and the existing private cap. -/
noncomputable section
namespace CofinalMainPrivateRowsCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps)
open CappedPrivateDescendantSlotCm (Row)
open ScheduledPrivateTraceCm (Visit)
open NumericFullPrivateTraceCm (Trace)
open CofinalMainSignedMountCm (capPort capPrivate mainPort)
open private rows_cons from NumericFullPrivateTraceCm

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 4600000

variable {N k : ℕ} {I : Reduced N} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
variable {caps : Caps} {vs : List (Visit I)} {before after : List Bool}

def augmented (r : Row N) := FullPrivateParityCm.augmented r.retained

theorem retained (trace : Trace rh grh k I caps vs before after) :
    ∃ rows : List (Row N), rows.map augmented=NumericFullPrivateTraceCm.rows vs ∧
      ∀ row∈rows,row.original.endpoint.a≤N := by
  induction trace with
  | done => exact ⟨[],rfl,by simp⟩
  | @step visit rest before middle tail after eligible margin sample report trace ih =>
    obtain ⟨rows,aligned,fit⟩ := ih
    rw [rows_cons]
    cases response : visit.response with
    | none =>
      refine ⟨rows,?_,fit⟩
      simpa only [NumericFullPrivateTraceCm.kept,response,Option.map_none,Option.toList_none,List.nil_append]
        using aligned
    | some state =>
      rw [response] at report
      let row := Row.fromScreen rh grh visit.row report
      refine ⟨row::rows,?_,?_⟩
      · simp only [List.map_cons,aligned,NumericFullPrivateTraceCm.kept,response,Option.map_some,
          Option.toList_some,List.singleton_append]
        rfl
      · intro current mem
        rcases List.mem_cons.mp mem with hit|old
        · subst current
          exact visit.fits
        · exact fit current old

theorem capped (trace : Trace rh grh k I caps vs before after) (q : PrivateArrayQuotaMountCm.Query)
    (_sameN : q.N=N) :
    ∃ rows : List (Row N), rows.map augmented =
      (NumericFullPrivateTraceCm.rows vs).take (PrivateArrayQuotaMountCm.target q) ∧
      ∀ row∈rows,row.original.endpoint.a≤N := by
  obtain ⟨rows,aligned,fit⟩ := retained trace
  refine ⟨rows.take (PrivateArrayQuotaMountCm.target q),?_,?_⟩
  · rw [List.map_take,aligned]
  · intro row mem
    exact fit row (List.mem_of_mem_take mem)

theorem physical (trace : Trace rh grh k I caps vs before after) (q : PrivateArrayQuotaMountCm.Query)
    (sameN : q.N=N) (source : Store CofinalGroupedAndWideCm.Tape Cell)
    (stored : source (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream ((NumericFullPrivateTraceCm.rows vs).take
        (PrivateArrayQuotaMountCm.target q))).reverse) :
    ∃ rows : List (Row N),
      source (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
        (PrivateArchiveCapCm.stream (rows.map augmented)).reverse ∧
      ∀ row∈rows,row.original.endpoint.a≤N := by
  obtain ⟨rows,printed,fit⟩ := capped trace q sameN
  exact ⟨rows,by rw [printed]; exact stored,fit⟩

end CofinalMainPrivateRowsCm

#print axioms CofinalMainPrivateRowsCm.retained
#print axioms CofinalMainPrivateRowsCm.physical
