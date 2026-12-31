module

public import WideRelaxedAuxShapeCm
public import WideAuxSignedCm
public import Batteries.Tactic.OpenPrivate
public import WideAuxSourceCm
import all WideAuxSourceCm
import all WideAuxSignedCm
import all CappedPrivateDescendantDemandCm

public section

/-! A numbered high Main demand uses the separate-cutoff auxiliary
interpreter on the reached resident field. The output retains both the
returned word and the signed replacement using the original field stamp. -/
noncomputable section
namespace WideRelaxedAuxSourceCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (state)
open BitTape.Private.Source (outTree)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open RelaxedDispatchCm (Mount)
open WideAuxSourceCm (input)
open WideAuxSignedCm (output fee close close_row close_other rule)
open FifthSignedSourceWord (RationalKey)
open private prepare from WideAuxSourceCm

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

variable {N W : ℕ} {c : Mount N}

def block := Suspend.step prepare close RelaxedDescentCm.engine

@[expose] def price (c : Mount N) (W algCost occurrence i p : ℕ) (o : Outcome N Word) :=
  WideAuxSignedCm.price c.field occurrence i p o (RelaxedDescentCm.price c W algCost)

theorem run (ready : Mount.Ready c W) (algCost : ℕ)
    (reportBound : ∀ R, c.field.Active R → RelaxedDescentCm.reportUnit c W * LateInternalGatePrices.genus R.child ≤ algCost)
    (occurrence i p : ℕ) (fits : p.size ≤ W) {bits tail : List Bool} {o : Outcome N Word}
    (hit : c.top p bits=some (o,tail)) :
    ∃ used, bits=used++tail ∧
      block.Exec (state (input c.field occurrence i p) true) (state (output occurrence i p o) false)
        used (price c W algCost occurrence i p o) := by
  have begin : Call prepare (input c.field occurrence i p) (.pair (c.field.root p) (.bit true)) 30 := by
    apply Call.body
    exact (((Within.literal.mk Within.arg.right.right).mk
      (Within.arg.left.right.mk Within.literal)).mk Within.literal).mono (by decide)
  obtain ⟨used,suffix,_,ran⟩ := RelaxedDescentCm.run ready algCost reportBound p fits hit
  have done : Call close (.pair (outTree o) (input c.field occurrence i p))
      (.pair (output occurrence i p o) (.bit false)) (fee occurrence p o) := by
    cases o with
    | failed => exact close_other c.field occurrence i p .failed (by nofun)
    | factor d proper => exact close_other c.field occurrence i p (.factor d proper) (by nofun)
    | row w =>
      obtain ⟨a,rest,rat,shape,head,_,_⟩ := WideRelaxedAuxShapeCm.top c p hit
      subst w
      exact close_row c.field occurrence i p a rest rat head
  exact ⟨used,suffix,Suspend.go begin ran done⟩

theorem low (c : Mount N) (p occurrence i : ℕ)
    {bits tail : List Bool} {w : Word} (hit : c.top p bits=some (.row w,tail))
    {q : ℕ} {e : ℤ} (mem : (.inl (.prime q), e) ∈ (rule occurrence i p w).2) :
    q≤c.rational := by
  obtain ⟨a,rest,rat,shape,tag,headBound,tailBound⟩ := WideRelaxedAuxShapeCm.top c p hit
  subst w
  simp only [rule, WideAuxSignedCm.terms, List.mem_append] at mem
  rcases mem with first | restMem
  · simp only [WideAuxSignedCm.headTerms,tag,List.tail_cons,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at first
    rcases first with sign | denom | rat | atom
    · cases sign
    · cases denom
    · obtain ⟨⟨q',m⟩, got, same⟩ := List.mem_map.mp rat
      have eq : q'=q := RationalKey.prime.inj (Sum.inl.inj (congrArg Prod.fst same))
      subst q'
      exact headBound _ got
    · cases atom
  · have seen : (.inl (.prime q),e) ∈ InitialMainSignedRowCm.entries occurrence i [((0,1),rest)] := by
      simpa [InitialMainSignedRowCm.entries] using restMem
    obtain ⟨row, only, b, present, m, factor, _⟩ := InitialMainSignedRowCm.prime_origin seen
    have eq := List.mem_singleton.mp only
    subst row
    exact tailBound b present (q,m) factor

end WideRelaxedAuxSourceCm

#print axioms WideRelaxedAuxSourceCm.run
#print axioms WideRelaxedAuxSourceCm.low
