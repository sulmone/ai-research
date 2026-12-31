module

public import TerminalRelaxedTrialCm
public import BitTapeSharpSources
import all BitTapeSharpSources

public section

/-! The mounted rational cutoff travels in the resident key through each
child request. Brown's dispatcher still selects frames and rejects out-of-band
primes. The final dispatch step replaces the rational report cutoff alone. -/
noncomputable section
namespace RelaxedDispatchCm

open BitTape
open BitTape.Public (Field Resident lookup suffix)
open BitTape.Private.Source (Dispatched dispatchTree)
open BitTape.Trial (Ok request)
open BitTape.Trial.Auxiliary (context)
open BitXCode (T num)
open BitYCost (Call Within)
open BitYSource.Rank (Request)
open BitAuxiliaryNumberSchedule (Frame Schedule)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open SmallFactorStreamedTrials (Input ret)
open ReachedAuxiliarySource (inPrimeInterval)

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000

variable {N W : ℕ}

structure Mount (N : ℕ) where
  source : Field N
  rational : ℕ

@[expose] def Mount.field (c : Mount N) : Field N :=
  {c.source with key := .pair c.source.key (num c.rational)}

namespace Mount

variable (c : Mount N)

@[expose] def localJob (R : Frame) (m : AuxiliaryExecutedFrame.Mode) (rows : List Frame)
    (children : BitYSource.Kids.Branch N) :
    Request N :=
  let j := c.field.job R m rows
  {j with params := {j.params with y := c.rational, child := children}}

@[expose] def descend (m : AuxiliaryExecutedFrame.Mode) : List Frame → Input (Outcome N Word)
  | [] => ret .failed
  | R :: rows =>
      let children (q : ℕ) (s : ZMod q) : Input (Outcome N Word) :=
        if inPrimeInterval c.field.S.base c.field.S.first.child q then
          descend (.internal q s) (lookup q rows)
        else ret .failed
      let trial := TerminalRelaxedTrialCm.trial (c.localJob R m rows children) m c.field.rh c.field.grh
      BitYSource.Frame.run trial c.field.raw c.field.alg (Field.cand N)
termination_by rows => rows.length
decreasing_by
  exact (suffix q rows).length_le.trans_lt (by simp)

@[expose] def children (rows : List Frame) (q : ℕ) (s : ZMod q) : Input (Outcome N Word) :=
  if inPrimeInterval c.field.S.base c.field.S.first.child q then
    c.descend (.internal q s) (lookup q rows)
  else ret .failed

@[expose] def job (R : Frame) (m : AuxiliaryExecutedFrame.Mode) (rows : List Frame) : Request N :=
  c.localJob R m rows (c.children rows)

@[expose] def frame (R : Frame) (m : AuxiliaryExecutedFrame.Mode) (rows : List Frame) : Dispatched N :=
  .frame (c.field.resume m rows) (c.job R m rows) c.field.raw c.field.alg (Field.cand N)

@[expose] def issue (m : AuxiliaryExecutedFrame.Mode) : List Frame → Dispatched N
  | [] => .failed
  | R :: rows => c.frame R m rows

@[expose] def initial (p : ℕ) : Dispatched N :=
  if inPrimeInterval c.field.S.base c.field.S.first.parent p then
    c.frame c.field.S.first (.source p) c.field.S.tail
  else .failed

@[expose] def next (rows : List Frame) (q : ℕ) (s : ZMod q) : Dispatched N :=
  if inPrimeInterval c.field.S.base c.field.S.first.child q then
    c.issue (.internal q s) (lookup q rows)
  else .failed

@[expose] def top (p : ℕ) : Input (Outcome N Word) :=
  if inPrimeInterval c.field.S.base c.field.S.first.parent p then
    c.descend (.source p) (c.field.S.first :: c.field.S.tail)
  else ret .failed

theorem descend_cons (m : AuxiliaryExecutedFrame.Mode) (R : Frame) (rows : List Frame) :
    c.descend m (R :: rows) =
      BitYSource.Frame.run (TerminalRelaxedTrialCm.trial (c.job R m rows) m c.field.rh c.field.grh)
        c.field.raw c.field.alg (Field.cand N) := by
  rw [descend]
  rfl

/-- Keep the stock frame's context, strip, algebraic cutoff and quotas. -/
private def patchBody : T :=
  let data := T.arg
  let req := data.fst
  let ctx := req.fst
  let bound := ctx.snd.fst.fst.fst.snd
  let params := req.snd.snd.snd
  let adjusted := params.fst.mk (params.snd.fst.mk (bound.mk params.snd.snd.snd))
  let request := ctx.mk (req.snd.fst.mk (req.snd.snd.fst.mk adjusted))
  T.branch data (.literal .nil) (request.mk data.snd)

private def patch : T := .pair patchBody .nil

private theorem patch_failed : Call patch .nil .nil 100 :=
  Call.body ((Within.no Within.arg Within.literal).mono (by decide))

private theorem patch_frame (R : Frame) (m : AuxiliaryExecutedFrame.Mode) (rows : List Frame) :
    Call patch (dispatchTree (c.field.frame R m rows)) (dispatchTree (c.frame R m rows)) 100 := by
  let input := dispatchTree (c.field.frame R m rows)
  let env := TreeIO.frame patchBody input .nil
  have a : Within .arg env input 2 := .arg
  have req := a.left
  have ctx := req.left
  have rational := ctx.right.left.left.left.right
  have params := req.right.right.right
  have adjusted := params.left.mk (params.right.left.mk (rational.mk params.right.right.right))
  have patched := ctx.mk (req.right.left.mk (req.right.right.left.mk adjusted))
  apply Call.body
  exact (a.yes (patched.mk a.right)).mono (by omega)

private theorem patch_issue (m : AuxiliaryExecutedFrame.Mode) (rows : List Frame) :
    Call patch (dispatchTree (c.field.issue m rows)) (dispatchTree (c.issue m rows)) 100 := by
  cases rows with
  | nil => exact patch_failed
  | cons R rest => exact c.patch_frame R m rest

def dispatch : T :=
  .pair (.app (.literal patch) (.app (.literal Field.dispatch) .arg)) .nil

private theorem compose {key stock result : T} {cost : ℕ}
    (stockCall : Call Field.dispatch key stock cost) (patchCall : Call patch stock result 100) :
    Call dispatch key result (cost + 110) := by
  apply Call.body
  exact (patchCall.run Within.literal (stockCall.run Within.literal Within.arg)).mono (by omega)

theorem root_call (p : ℕ) :
    Call dispatch (c.field.root p) (dispatchTree (c.initial p)) (c.field.rootCost p + 110) := by
  apply compose (c.field.root_call p)
  unfold Field.initial initial
  split
  · exact c.patch_frame _ _ _
  · exact patch_failed

theorem child_call (m : AuxiliaryExecutedFrame.Mode) (rows : List Frame) (q : ℕ) (s : ZMod q) :
    Call dispatch (c.field.child m rows q s) (dispatchTree (c.next rows q s))
      (c.field.nextCost rows q + 110) := by
  apply compose (c.field.child_call m rows q s)
  unfold Field.next next
  split
  · exact c.patch_issue _ _
  · exact patch_failed

@[expose] def coefficient : T :=
  let key := T.snd .arg
  .pair (.app (.literal BitTape.Public.formCode) key.fst.fst.fst.fst) .nil

theorem coefficient_call {v : T} {K : ℕ}
    (read : Call BitTape.Public.formCode c.source.key v K)
    (m : AuxiliaryExecutedFrame.Mode) (rows : List Frame) :
    Call coefficient (c.field.resume m rows) v (K + 11) := by
  apply Call.body
  exact (read.run Within.literal Within.arg.right.left.left.left.left).mono (by omega)

@[expose] def span (W : ℕ) : ℕ := Field.span W + 4 * c.rational.size + 1

structure Ready (c : Mount N) (W : ℕ) : Prop where
  sized : c.field.Bound W
  childLabels : 3 * N.size + 1 ≤ W
  read : ∀ m rows, Call coefficient (c.field.resume m rows) c.field.code (c.span W)

@[expose] def mounted {k : ℕ} [NeZero N] {l : BitTape.Probe.Cache.Load k N}
    {x : l.D.Probes} {u : List Bool} (r : Resident l x u)
    (i : Fin (BitPublicPivotCursor.draws l.D).length) (geometry : Resident.Geometry l i)
    (S : Schedule) (rational : ℕ) : Mount N :=
  ⟨{r.field i geometry with S := S}, rational⟩

theorem mounted_ready {k : ℕ} [NeZero N] {l : BitTape.Probe.Cache.Load k N}
    {x : l.D.Probes} {u : List Bool} (r : Resident l x u)
    (i : Fin (BitPublicPivotCursor.draws l.D).length) (geometry : Resident.Geometry l i)
    (S : Schedule) (rational : ℕ)
    (sized : (mounted r i geometry S rational).field.Bound W) (childLabels : 3 * N.size + 1 ≤ W)
    (room : BitTape.Public.formTime k N + 11 ≤ (mounted r i geometry S rational).span W) :
    Ready (mounted r i geometry S rational) W :=
  ⟨sized, childLabels, fun m rows =>
    ((mounted r i geometry S rational).coefficient_call (r.readForm i) m rows).mono room⟩

end Mount
end RelaxedDispatchCm

#print axioms RelaxedDispatchCm.Mount.root_call
#print axioms RelaxedDispatchCm.Mount.child_call
#print axioms RelaxedDispatchCm.Mount.mounted_ready
