/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNativeSparseWeightsCm
public import CofinalFinalPivotWeightsCm
import all MainExpandedAtomParityCm
import all MainTerminalCharacterCm

@[expose] public section

/-! A narrow ideal coordinate has a single fixed evaluator on the
reached archive table. All eligible rows use that same evaluator,
even when their post-peel atom occurrences and exponents differ. -/
noncomputable section
namespace CofinalNarrowHighTraceCm

open SparseParityRuns (Entry weight)
open Wave3GCRTParityLabels (Column code weight_append)
open PhysicalSignedPeelingCm (StampedAtom)
open ExpandedSignedSplitCm (SignedAtom atomPart)
open MixedExpandedFlagsCm (Resident Trace)
open MainExpandedAtomParityCm (Input)
open CofinalFinalPivotWeightsCm (localWeight algebraic)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 37000
set_option maxHeartbeats 8400000

def stored (c : Resident) (a : StampedAtom) : List (Entry Column) :=
  if 2 ≤ a.field then
    match c.archive[a.ordinal-c.base]? with
    | some (.archive req _ _)=>req.other
    | _=>[]
  else []

def read (c : Resident) (k : Column) (a : StampedAtom) : ZMod 2 := weight code k (stored c a)

theorem lower_zero (c : Resident) (k : Column) (a : StampedAtom) (lower : a.field < 2) :
    read c k a=0 := by
  unfold read stored
  rw [ite_eq_right (Nat.not_le_of_lt lower)]
  rfl

theorem reached_archive {c : Resident} {a : SignedAtom} (n : MixedExpandedFlagsCm.Narrow c a) (k : Column) :
    read c k a.1=weight code k n.request.other := by
  unfold read stored
  rw [ite_eq_left n.canonical]
  have index : a.1.ordinal-c.base=n.slot := by have h:=n.attached; omega
  rw [index,n.archived]

private theorem code_absent (k : Column) (xs : List (Entry Column))
    (off : ∀ e∈xs,e.1≠k) : weight code k xs=0 := by
  unfold weight
  have clear :
      xs.map (fun e : Entry Column =>
          if Wave3GCRTParityLabels.code e.1 = Wave3GCRTParityLabels.code k then e.2 else 0)
        = xs.map (fun _ => 0) :=
    List.map_congr_left (fun e h =>
      ite_eq_right fun eq => off e h (Wave3GCRTParityLabels.code_injective eq))
  rw [clear]
  simp

private theorem direct_zero (a : Input) {field label : ℕ} (split : a.atom.field≠field) :
    weight code (.ideal field label) (MainExpandedAtomParityCm.flags a)=0 := by
  apply code_absent
  intro e present equal
  unfold MainExpandedAtomParityCm.flags at present
  split at present
  · cases present
  · change e∈(MainTerminalSurveyFormatCm.fromAtom a.atom.field a.atom.atom++[])++
      MainTerminalCharacterCm.characters (MainExpandedAtomParityCm.reader a) at present
    rw [List.append_nil] at present
    rcases List.mem_append.mp present with ideal|probe
    · obtain ⟨f,_,rfl⟩ := List.mem_map.mp ideal
      exact split (Column.ideal.inj equal).1
    · obtain ⟨j,own⟩ := MainTerminalCharacterCm.same_occurrence _ probe
      rw [own] at equal
      cases equal

def atoms (c : Resident) (k : Column) (as : List SignedAtom) : ZMod 2 :=
  (as.map fun a=>(a.2:ZMod 2)*read c k a.1).sum

theorem trace {c : Resident} {as : List SignedAtom} {es : List (Entry Column)} {fee : ℕ}
    (actual : Trace c as es fee) (field label : ℕ) (high : 2 ≤ field) :
    weight code (.ideal field label) es=atoms c (.ideal field label) as := by
  induction actual with
  | done=>rfl
  | @main a tail out spent before home ready rest ih=>
    have foreign : ready.input.atom.field≠field := by change a.1.field≠field; omega
    have small : a.1.field < 2 := by omega
    simp only [weight_append,direct_zero ready.input foreign,ih,atoms,List.map_cons,List.sum_cons,
      lower_zero c _ a.1 small,mul_zero,zero_add]
  | @wide a tail out spent after later home ready rest ih=>
    have foreign : ready.input.atom.field≠field := by change a.1.field≠field; omega
    have small : a.1.field < 2 := by omega
    simp only [weight_append,direct_zero ready.input foreign,ih,atoms,List.map_cons,List.sum_cons,
      lower_zero c _ a.1 small,mul_zero,zero_add]
  | @narrow a tail out spent ready rest ih=>
    change weight code (.ideal field label) (ready.flags++out)=
      (a.2:ZMod 2)*read c (.ideal field label) a.1+atoms c (.ideal field label) tail
    rw [weight_append,CofinalNativeSparseWeightsCm.narrow_flag_weight,←reached_archive ready,ih]

theorem projected (c : Resident) (k : Column) (es : List (SignedPeelingSubstitutionCm.Entry StampedAtom)) :
    atoms c k (atomPart es)=algebraic (read c k) es := by
  induction es with
  | nil=>rfl
  | cons e rest ih=>
    rcases e with ⟨(tag|a),exp⟩
    · change atoms c k (atomPart rest)=0+algebraic (read c k) rest
      rw [zero_add,ih]
    · change (exp:ZMod 2)*read c k a+atoms c k (atomPart rest)=
        (exp:ZMod 2)*read c k a+algebraic (read c k) rest
      rw [ih]

theorem numeric {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : ReachedMixedLedgerCm.Ready (N:=N) c field report limit) (i label : ℕ) (high : 2 ≤ i) :
    weight id (code (.ideal i label)) r.expanded.expanded.terms=
      algebraic (read c.probes (.ideal i label))
        (SignedPeelingSubstitutionCm.peel (WideCompletionGateCm.eligible report c.wide++c.narrow) r.signed.entries) := by
  rw [CofinalNativeSparseWeightsCm.ideal_weight]
  exact (trace r.reached i label high).trans (projected c.probes _ _)

end CofinalNarrowHighTraceCm

#print axioms CofinalNarrowHighTraceCm.reached_archive
#print axioms CofinalNarrowHighTraceCm.trace
#print axioms CofinalNarrowHighTraceCm.numeric
