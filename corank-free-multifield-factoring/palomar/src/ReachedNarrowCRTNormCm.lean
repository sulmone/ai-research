/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedCRTCertificateCm
public import PrivateMixedDriverTailCm
public import Batteries.Tactic.OpenPrivate
import all ReachedSignedEndpointCm

@[expose] public section

/-! The reached rational fold and the reached field packet product
certify the reference CRT root's norm square on the actual reply. -/
noncomputable section
namespace ReachedNarrowCRTNormCm

open BitTape
open NativeMixedLedger (Family)
open ReachedMixedLedgerCm (Ready)
open ExpandedLedgerSurveyCm (rows row)
open InitialMainSignedLedgerCm (ReachedRow)
open FifthSignedSourceWord (RationalKey)
open SparseSequentialProducts (coordinates)
open SelectedRationalRootsCm (chosen)
open SelectedPeeledParityCm (ArchiveOnly)
open PrintedPublicMatrixLayout (entriesValue exponentVector aggregateValue)
open ReachedSignedEvaluatorCm (Source entries picked signed)
open LiteralPublicFieldRoot (evaluate)
open PrivateMixedCRTCertificateCm (table_length)
open private chosenMap from ReachedSignedEndpointCm
open scoped Classical

set_option maxRecDepth 39000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 100000

variable {N k : ℕ} [NeZero N]

def rationalValue (v : RationalKey → (ZMod N)ˣ) {c : MixedMainFrameCallbackCm.Resident}
    {field limit : ℕ} {report : List Bool} (r : Ready (N:=N) c field report limit) : ZMod N :=
  entriesValue (G:=(ZMod N)ˣ) v
    (ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries)

theorem square {J : Type} (l : PrivateMixedDriverTailCm.Ledger N)
    (p : PrivateMixedRationalTailCm.Caps) (family : Family N k)
    (val : RationalKey → (ZMod N)ˣ) (budget : ℕ)
    (archive : ∀ r ∈ l.resident.probes.archive, ArchiveOnly r)
    (dep : Fin (rows l.records).length → ZMod 2)
    (kernel : (PrivateLedgerColumnCm.matrix (rows l.records)).transpose.mulVec dep=0)
    (a z : ZMod N) (ps : List (MultiFieldFoldCm.Packet N))
    (fields : List J)
    (algebraic : Ready (N:=N) l.resident l.windows.field l.report l.peelLimit → J → ZMod N)
    (unit : ∀ e ∈ signed (PrivateMixedRationalTailCm.picked l.signed (some (coordinates dep))),
      family.keyResidue e.1 = (val e.1 : ZMod N))
    (rational : (PrivateMixedRationalTailCm.eval p family l.signed (some (coordinates dep))).1 = .row a)
    (recovered : MultiFieldFoldCm.outcome budget ps a = .row z)
    (fieldValues : (ps.map (fun pack => (pack.factors.map (evaluate pack.root)).prod *
      (evaluate pack.root pack.denominator)⁻¹^2)).prod =
      (fields.map (fun j => ((chosen l.retained (some (coordinates dep))).map
        (fun r => algebraic r j)).prod)).prod)
    (rowValues : ∀ r ∈ chosen l.retained (some (coordinates dep)),
      rationalValue val r * (fields.map (algebraic r)).prod = (r.source.row.original.endpoint.a : ZMod N)) :
    z^2 = ((chosen l.retained (some (coordinates dep))).map
      (fun r => (r.source.row.original.endpoint.a : ZMod N))).prod := by
  let reply : Pick.Answer := some (coordinates dep)
  let rowEntries (r : Ready (N:=N) l.resident l.windows.field l.report l.peelLimit) := ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries
  let view := l.retained.map rowEntries
  have parity : ∀ key, Even (exponentVector (SelectedRationalRootsCm.selectedEntries view reply) key) := by
    have got := PrivateMixedSelectedParityCm.selected l.retained archive dep kernel
    rw [List.map_map] at got
    exact got
  have nativeRows : (ReachedSignedRationalArchiveCm.rows l.signed).map entries = view := by
    simp only [ReachedSignedRationalArchiveCm.rows,PrivateMixedDriverTailCm.Ledger.signed,List.map_map]
    rfl
  have word : signed (PrivateMixedRationalTailCm.picked l.signed reply) =
      SelectedRationalRootsCm.selectedEntries view reply := by
    rw [PrivateMixedRationalTailCm.picked,←ReachedSignedEndpointCm.entries_eq,nativeRows]
  have rationalOutcome : SelectedRationalRootsCm.publicOutcome p.budget family.keyResidue view reply=.row a := by
    rw [←nativeRows,←ReachedSignedEndpointCm.evaluator_value]
    exact rational
  let e := exponentVector (SelectedRationalRootsCm.selectedEntries view reply)
  have signedSquare := Wave3GCRTRecoveredSquare.rational_square p.budget family.keyResidue val view reply a
    e.support (by rw [←word]; exact unit) parity (by rfl) rationalOutcome
  have ratProduct : a^2=((chosen l.retained reply).map (rationalValue val)).prod := by
    rw [signedSquare]
    change ((e.prod (fun key i=>val key^i) : (ZMod N)ˣ):ZMod N)=_
    rw [show e=exponentVector (SelectedRationalRootsCm.selectedEntries view reply) from rfl, aggregateValue]
    rw [SelectedRationalRootsCm.selectedEntries,show view=l.retained.map rowEntries from rfl,chosenMap]
    generalize chosen l.retained reply = selected
    induction selected with
    | nil => simp [entriesValue]
    | cons r rest ih =>
      simp only [List.map_cons,List.flatten_cons,entriesValue,List.map_append,List.prod_append,Units.val_mul,
        List.prod_cons,rationalValue,rowEntries] at ih ⊢
      rw [ih]
  exact Wave3GCRTRecordProduct.reached_endpoint_norm_square budget ps (chosen l.retained reply)
    fields (rationalValue val) algebraic a z (fun r=>(r.source.row.original.endpoint.a : ZMod N))
    recovered ratProduct fieldValues rowValues

end ReachedNarrowCRTNormCm

#print axioms ReachedNarrowCRTNormCm.square
