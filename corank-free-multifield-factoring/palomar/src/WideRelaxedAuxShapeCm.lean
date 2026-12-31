module

public import RelaxedReturnedColumnsCm
public import Batteries.Tactic.OpenPrivate
import all RelaxedReturnedColumnsCm

@[expose] public section

/-! The actual source restoration inserts one parent prime. The other
rational factors come from reports at the mounted rational cutoff. -/
noncomputable section
namespace WideRelaxedAuxShapeCm

open MainInternalChildLoop (ordered)
open MainInternalRequestLoop (Word)
open BitTape.Trial.Auxiliary (task inside)
open FifthSourceIncidence (pointSlope)
open RelaxedAnchorWitnessCm (ChildRows frame_trace)
open RelaxedDispatchCm (Mount)
open private descent_valid children_success from RelaxedReturnedColumnsCm

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {N : ℕ}

theorem top (c : Mount N) (p : ℕ) {bits tail : List Bool} {w : Word}
    (hit : c.top p bits=some (.row w,tail)) :
    ∃ a rest rat, w=a::rest ∧ a.rational=(p,1)::rat ∧
      (∀ e ∈ rat,e.1≤c.rational) ∧ (∀ a ∈ rest, ∀ e ∈ a.rational,e.1≤c.rational) := by
  have root := (RelaxedAnchorWitnessCm.root_row hit).1
  unfold Mount.top at hit
  rw [ite_eq_left root] at hit
  obtain ⟨i,rat,alg,children,_,_,rational,_,shape,trace⟩ := frame_trace hit
  let v := (task (c.job c.field.S.first (.source p) c.field.S.tail) (inside (.source p)) i).v
  change ChildRows (fun q => c.children c.field.S.tail q (pointSlope q v))
    (ordered c.field.S.base c.field.bad alg) children at trace
  change w = ⟨p,v,(p,1)::rat,alg⟩ :: children.flatten at shape
  refine ⟨_,children.flatten,rat,shape,rfl,fun e mem => (rational.2.1 e mem).2.1,?_⟩
  apply AuxiliaryReturnedTrace.everyJoined _ trace
  intro q _ word reached a mem e factor
  obtain ⟨coins,suffix,done⟩ := reached
  obtain ⟨prime,ran⟩ := children_success done
  have valid := (descent_valid c _ (le_max_left c.rational 1) (le_max_right c.rational 1) _
    (BitTape.Public.lookup q c.field.S.tail) le_rfl (.internal q (pointSlope q v)) prime
    (le_max_right _ _) _ _ word ran a mem).2
  obtain ⟨prime,upper,_⟩ := valid.2.1 e factor
  exact (le_max_iff.mp upper).resolve_right (not_le_of_gt prime.one_lt)

end WideRelaxedAuxShapeCm

#print axioms WideRelaxedAuxShapeCm.top
