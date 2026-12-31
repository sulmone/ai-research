/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTReplyCm
public import BitYLocalAccess
public import Batteries.Tactic.OpenPrivate
import all BitYLocalAccess
import all MixedExpandedFlagsCm
import all ExpandedSignedParityCm
import all ExpandedPublicFrameCm

@[expose] public section

/-! The public callback reads reached descendants and resident probe
data. Its signed archive and sparse reply do not read private scalars. -/
noncomputable section
namespace ReachedNarrowCRTPublicCm

open BitTape BitXCode
open NativeMixedLedger (Family)
open ReachedMixedLedgerCm (Ready)
open PrivateMixedDriverTailCm (Ledger)
open ExpandedLedgerSurveyCm (row rows)
open WideCompletionGateCm (eligible)
open ExpandedSignedSplitCm (atomPart)
open SelectedSignedFieldPacketCm (Recipe)
open MainInternalChildLoop (Outcome)
open Wave3GCRTParityLabels (Column code)
open private walked env from MixedExpandedFlagsCm
open scoped Classical

set_option maxRecDepth 38000
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 125000

private theorem flagPack_injective :
    Function.Injective (BitYFlag.pack (α:=Column) code) := by
  intro a
  induction a with
  | nil =>
    intro b eq
    cases b with
    | nil => rfl
    | cons e bs => cases eq
  | cons e a ih =>
    intro b eq
    cases b with
    | nil => cases eq
    | cons f b =>
      change T.pair (BitYFlag.entry (code e.1) e.2) (BitYFlag.pack code a) =
        T.pair (BitYFlag.entry (code f.1) f.2) (BitYFlag.pack code b) at eq
      obtain ⟨head,tail⟩ := T.pair.inj eq
      change T.pair (num (code e.1)) (residue 2 e.2) =
        T.pair (num (code f.1)) (residue 2 f.2) at head
      obtain ⟨key,value⟩ := T.pair.inj head
      have first := Wave3GCRTParityLabels.code_injective (BitYLocal.num_inj key)
      have second : e.2=f.2 := ZMod.val_injective 2 (BitYLocal.num_inj value)
      rw [Prod.ext first second,ih tail]

theorem flags_same {a b : MixedExpandedFlagsCm.Resident} (probe : a.tree=b.tree)
    {xs : List ExpandedSignedSplitCm.SignedAtom} {f g : List (SparseParityRuns.Entry Column)}
    {u v : ℕ} (left : MixedExpandedFlagsCm.Trace a xs f u) (right : MixedExpandedFlagsCm.Trace b xs g v) :
    f=g := by
  have x := walked left
  have y := walked right
  have same : env a xs=env b xs := by rw [env,env,probe]
  rw [same] at x
  exact flagPack_injective (BitYLocal.unique x y.value)

theorem row_same {N field roomA roomB : ℕ} {a b : MixedMainFrameCallbackCm.Resident} {fa fb : List Bool}
    (left : Ready (N:=N) a field fa roomA) (right : Ready (N:=N) b field fb roomB)
    (ordinal : left.source.index=right.source.index) (descendant : left.source.answer=right.source.answer)
    (rules : eligible fa a.wide ++ a.narrow=eligible fb b.wide ++ b.narrow)
    (probe : a.probes.tree=b.probes.tree) :
    PrivateMixedLedgersCm.result left=PrivateMixedLedgersCm.result right ∧
      row left.expanded=row right.expanded := by
  have input : left.source.sparse field=right.source.sparse field := by
    unfold InitialMainSignedLedgerCm.ReachedRow.sparse
    rw [ordinal,descendant]
  have base : left.signed=right.signed :=
    Option.some.inj (left.valid.symm.trans (input.trans right.valid))
  have expanded : PrivateMixedLedgersCm.result left=PrivateMixedLedgersCm.result right := by
    simp only [PrivateMixedLedgersCm.result,base,rules]
  have first := left.reached
  change MixedExpandedFlagsCm.Trace a.probes (atomPart (PrivateMixedLedgersCm.result left).entries)
    left.terms left.visits at first
  rw [expanded] at first
  have flags := flags_same probe first right.reached
  refine ⟨expanded,?_⟩
  simp only [ExpandedLedgerSurveyCm.row,Ready.expanded,ExpandedRelationParityCm.codes,
    ExpandedRelationParityCm.keys,ExpandedSignedParityCm.expanded,ite_true,base,rules,flags]

/-- Specify common public data at the existing callbacks. The output
field flags need no equality hypothesis. -/
structure Common {N : ℕ} (l r : Ledger N) : Prop where
  mainField : l.windows.field=r.windows.field
  retained : List.Forall₂
    (fun a b=>a.source.index=b.source.index ∧ a.source.answer=b.source.answer) l.retained r.retained
  rules : eligible l.report l.resident.wide ++ l.resident.narrow =
    eligible r.report r.resident.wide ++ r.resident.narrow
  probes : l.resident.probes.tree=r.resident.probes.tree

theorem inventory {N : ℕ} {l r : Ledger N} (same : Common l r) :
    l.signed=r.signed ∧ rows l.records=rows r.records ∧
      l.origins.map InitialMainSignedLedgerCm.ReachedRow.index =
        r.origins.map InitialMainSignedLedgerCm.ReachedRow.index ∧ l.count=r.count := by
  have all {a b : MixedMainFrameCallbackCm.Resident} {fa fb : List Bool}
      {f g c d : ℕ}
      (ls : List (Ready (N:=N) a f fa c)) (rs : List (Ready (N:=N) b g fb d))
      (field : f=g) (rules : eligible fa a.wide ++ a.narrow=eligible fb b.wide ++ b.narrow)
      (probe : a.probes.tree=b.probes.tree)
      (paired : List.Forall₂ (fun x y=>x.source.index=y.source.index ∧ x.source.answer=y.source.answer) ls rs) :
      ls.map PrivateMixedLedgersCm.result=rs.map PrivateMixedLedgersCm.result ∧
        ls.map (fun x=>row x.expanded)=rs.map (fun x=>row x.expanded) ∧
        ls.map (fun x=>x.source.index)=rs.map (fun x=>x.source.index) := by
    subst g
    induction paired with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | @cons x y xs ys h rest ih =>
      have eq := row_same x y h.1 h.2 rules probe
      exact ⟨congrArg₂ List.cons eq.1 ih.1,congrArg₂ List.cons eq.2 ih.2.1,
        congrArg₂ List.cons h.1 ih.2.2⟩
  obtain ⟨signed,table,ids⟩ := all l.retained r.retained same.mainField same.rules same.probes same.retained
  have sameTable : rows l.records=rows r.records := by
    simpa only [Ledger.records,rows,List.map_map,Function.comp_def] using table
  have a := (PrivateMixedRowOrderCm.exact_count l.original l.mask l.retained l.shape l.selected).2
  have b := (PrivateMixedRowOrderCm.exact_count r.original r.mask r.retained r.shape r.selected).2
  refine ⟨signed,sameTable,?_,a.symm.trans ((congrArg List.length sameTable).trans b)⟩
  simpa only [Ledger.origins,List.map_map,Function.comp_def] using ids

private theorem count_transport (rs : List ExpandedLedgerSurveyCm.Record)
    (fair : Stream) (cursor : ℕ) {m n : ℕ} (equal : m=n)
    (ma : 0 < m) (mb : m≤(rows rs).length) (na : 0 < n) (nb : n≤(rows rs).length) :
    DescendantExpandedSparseCm.sparseAnswer rs ma mb fair cursor =
      DescendantExpandedSparseCm.sparseAnswer rs na nb fair cursor := by
  subst n
  rfl

theorem same_sparse {N : ℕ} {l r : Ledger N} (same : Common l r)
    (positiveA : 0<l.count) (positiveB : 0<r.count)
    (fair : Stream) (cursor : ℕ) :
    DescendantExpandedSparseCm.sparseAnswer l.records positiveA l.countFits fair cursor =
      DescendantExpandedSparseCm.sparseAnswer r.records positiveB r.countFits fair cursor := by
  have info := inventory same
  have fit : l.count≤(rows r.records).length := by rw [info.2.1.symm]; exact l.countFits
  exact (ReachedNarrowCRTReplyCm.same_rows l.records r.records info.2.1 positiveA l.countFits fit fair cursor).trans
    (count_transport r.records fair cursor info.2.2.2 positiveA fit positiveB r.countFits)

/-- The reached descendant callback uses the same factor-list input and
fair subblock. Its final verifier reads only the endpoint norm. -/
theorem same_descendant {N : ℕ} (src : BitDirectPrivateSlots.Trial N) (Q r : ℕ)
    (left right : CappedPrivateDescendantSlotCm.Row N)
    (norm : left.original.endpoint.a=right.original.endpoint.a) (factors : left.factors=right.factors)
    (bits : List Bool) (a b : Outcome N PrivateWordProduct.Records) (tailA tailB : List Bool)
    (seenA : BitDirectPrivateSlots.primes src left.factors bits=some (a,tailA))
    (seenB : BitDirectPrivateSlots.primes src right.factors bits=some (b,tailB)) :
    CappedPrivateDescendantSlotCm.result Q r left a=CappedPrivateDescendantSlotCm.result Q r right b ∧
      tailA=tailB := by
  rw [factors,seenB] at seenA
  obtain ⟨same,tail⟩ := Prod.mk.inj (Option.some.inj seenA.symm)
  refine ⟨?_,tail⟩
  subst b
  cases a <;> simp [CappedPrivateDescendantSlotCm.result,CappedPrivateDescendantSlotCm.accepted,norm,factors]; rfl

/-- Compare the literal rational output and the completed field fold
before the private scalar is read. -/
def publicResult {N k : ℕ} [NeZero N] (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (F : Family N k) (budget : ℕ) (recipes : List (Recipe N)) (reply : Pick.Answer) : Outcome N (ZMod N) :=
  match (PrivateMixedRationalTailCm.eval p F l.signed reply).1 with
  | .failed=>.failed
  | .factor d safe=>.factor d safe
  | .row a=>MultiFieldFoldCm.outcome budget (PrivateMixedRecoveryQueueCm.packets recipes l.signed reply) a

theorem same_result {N k : ℕ} [NeZero N] {l r : Ledger N} (same : Common l r)
    (p : PrivateMixedRationalTailCm.Caps) (F : Family N k) (budget : ℕ)
    (recipes : List (Recipe N)) (positiveA : 0<l.count) (positiveB : 0<r.count)
    (fair : Stream) (cursor : ℕ) :
    publicResult l p F budget recipes
      (DescendantExpandedSparseCm.sparseAnswer l.records positiveA l.countFits fair cursor) =
    publicResult r p F budget recipes
      (DescendantExpandedSparseCm.sparseAnswer r.records positiveB r.countFits fair cursor) := by
  have exactly := same_sparse same positiveA positiveB fair cursor
  have signed := (inventory same).1
  unfold publicResult
  rw [signed,exactly]

end ReachedNarrowCRTPublicCm

#print axioms ReachedNarrowCRTPublicCm.flags_same
#print axioms ReachedNarrowCRTPublicCm.inventory
#print axioms ReachedNarrowCRTPublicCm.same_result

#print axioms ReachedNarrowCRTPublicCm.same_descendant
