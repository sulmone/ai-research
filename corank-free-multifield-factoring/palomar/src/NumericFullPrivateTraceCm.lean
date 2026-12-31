/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScheduledFullPrivateTraceCm
public import NumericFullPrivateSlotCm
public import CompletedPrivateProvenanceCm
public import Batteries.Tactic.OpenPrivate
public import ScheduledPrivateTraceCm
import all ScheduledPrivateTraceCm
public import ScheduledPrivateFactorCm
import all ScheduledPrivateFactorCm
import all NumericFullPrivateSlotCm
import all ScheduledChronologicalPrivateCm
import all FullPrivateParityCm

public section

/-! The chronological framed loop storing full private exponent
reports, with the same raw slots and completion decisions. -/
noncomputable section
namespace NumericFullPrivateTraceCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps Counts)
open MainPrivateScreenReports (initial)
open ConfigurablePrivateScreensCm (scan)
open BitTape.Private.Capture.Slot (discovered)
open ScheduledPrivateTraceCm (Tape Visit jobs rawTree rawFrame bank station)
open private boot bootFee reloadAt runLink source station_yes station_no from ScheduledPrivateTraceCm
open private finish finish_normal finish_factor from ScheduledPrivateFactorCm

set_option maxRecDepth 29000
set_option maxHeartbeats 800000

variable {N k : ℕ} {I : Reduced N}

inductive Trace (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k : ℕ) (I : Reduced N) (caps : Caps) :
    List (Visit I) → List Bool → List Bool → Prop
  | done (bits : List Bool) : Trace rh grh k I caps [] bits bits
  | step {v : Visit I} {vs : List (Visit I)} {before middle tail after : List Bool}
      (eligible : v.counts.rows < caps.rows) (margin : BitXUncut.margin N ≤ middle.length)
      (sample : NumericPrivateDrawCm.cursor rh grh k N before = (some v.draw, middle))
      (report : scan rh grh N (List.ofFn (TenScreenNumericCm.window N))
        (initial v.row.endpoint.a v.positive) middle = some (v.response, tail))
      (rest : Trace rh grh k I caps vs tail after) : Trace rh grh k I caps (v::vs) before after

@[expose] def kept (v : Visit I) := v.response.map (ScheduledFullPrivateSlotCm.row v.row)

@[expose] def rows (vs : List (Visit I)) :=
  (ScheduledPrivateTraceCm.kept vs).map FullPrivateParityCm.augmented

@[expose] def entries (vs : List (Visit I)) (complete : Fin vs.length → Bool) : List CompletedPrivatePrefixCm.Entry :=
  (CompletedPrivateProvenanceCm.entries vs complete).map
    (fun p => (FullPrivateParityCm.augmented p.1, p.2))

theorem source_rows (vs : List (Visit I)) (complete : Fin vs.length → Bool) :
    CompletedPrivatePrefixCm.allRows (entries vs complete) = rows vs := by
  rw [show CompletedPrivatePrefixCm.allRows (entries vs complete) =
      (CompletedPrivatePrefixCm.allRows (CompletedPrivateProvenanceCm.entries vs complete)).map
        FullPrivateParityCm.augmented by
    simp only [CompletedPrivatePrefixCm.allRows, entries, List.map_map, Function.comp_def]]
  rw [CompletedPrivateProvenanceCm.source_rows]
  rfl

theorem completed_rows (vs : List (Visit I)) (complete : Fin vs.length → Bool) :
    CompletedPrivatePrefixCm.retained (entries vs complete) =
      (CompletedPrivateProvenanceCm.rows vs complete).map FullPrivateParityCm.augmented := by
  rw [← CompletedPrivateProvenanceCm.completed_rows]
  simp only [CompletedPrivatePrefixCm.retained, entries, List.filter_map, List.map_map, Function.comp_def]

theorem same_matrix (vs : List (Visit I)) (complete : Fin vs.length → Bool)
    (qs : List CorrectedPrivateSurveyCm.Public) :
    CorrectedPrivateSurveyCm.rows
      (CorrectedPrivateSurveyCm.table (CompletedPrivatePrefixCm.retained (entries vs complete)) qs) =
    CorrectedPrivateSurveyCm.rows
      (CorrectedPrivateSurveyCm.table (CompletedPrivateProvenanceCm.rows vs complete) qs) := by
  rw [completed_rows]
  simp only [CorrectedPrivateSurveyCm.rows, CorrectedPrivateSurveyCm.table, List.map_append,
    List.map_map, Function.comp_def]
  rfl

private theorem rows_cons (v : Visit I) (vs : List (Visit I)) :
    rows (v::vs) = (kept v).toList ++ rows vs := by
  cases e : v.response <;> simp [rows, kept, ScheduledPrivateTraceCm.kept, Visit.kept, e,
    ScheduledFullPrivateSlotCm.row]

private def step := boot.draw.seq (runLink.drawSub NumericFullPrivateSlotCm.block)
def lap := step.seq finish
def block := lap.again source

private theorem responseEq (v : Visit I) (prior : List TenScreenPrivateParityCm.Row) :
    NumericFullPrivateSlotCm.responseBank N prior v.row v.response =
      station N v.response.isSome (prior ++ (kept v).toList) := by
  cases e : v.response with
  | none =>
    simp only [e, kept, Option.map_none, Option.toList_none, Option.isSome_none, List.append_nil]
    change ScheduledPrivateReceiptCm.Single.skippedScheduled N prior = station N false prior
    exact (station_no N prior).symm
  | some s =>
    simp only [e, kept, Option.map_some, Option.toList_some, Option.isSome_some]
    change ScheduledChronologicalPrivateCm.returnBank N (prior ++ [ScheduledFullPrivateSlotCm.row v.row s]) =
      station N true (prior ++ [ScheduledFullPrivateSlotCm.row v.row s])
    exact (station_yes N _).symm

private theorem visit_exec (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    {caps : Caps} (v : Visit I) (eligible : v.counts.rows < caps.rows)
    {before middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : NumericPrivateDrawCm.cursor rh grh k N before = (some v.draw, middle))
    (report : scan rh grh N (List.ofFn (TenScreenNumericCm.window N))
      (initial v.row.endpoint.a v.positive) middle = some (v.response, tail))
    (now : Bool) (prior : List TenScreenPrivateParityCm.Row) (rest : List Cell) :
    ∃ used work, before = used ++ tail ∧ lap.Exec
      (bank (station N now prior) (v.frame ctx caps ++ rest) (TreeIO.tape (num N)))
      (bank (station N v.response.isSome (prior ++ (kept v).toList)) rest (TreeIO.tape (num N))) used work := by
  have loaded := reloadAt I ctx caps v.remaining v.launched v.counts now prior rest
  obtain ⟨used,slotWork,split,reached⟩ := NumericFullPrivateSlotCm.accepted rh grh odd installed ctx key
    I v.draw caps v.remaining v.launched v.counts eligible v.row v.endpoint v.positive v.fits
    margin sample report v.parityWidth v.columnsFit prior
  rw [responseEq] at reached
  have exec := runLink.drawRun reached
    (m := bank (ScheduledChronologicalPrivateCm.initialBank ctx I caps v.remaining v.launched v.counts prior)
      rest (TreeIO.tape (num N)))
    (s := bank (station N v.response.isSome (prior ++ (kept v).toList)) rest (TreeIO.tape (num N)))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|b) h; cases h; cases b <;> rfl)
  have passed := finish_normal N v.response.isSome (prior ++ (kept v).toList) rest (TreeIO.tape (num N))
  refine ⟨used,bootFee N now (v.boot ctx caps)+1+slotWork+1+3,split,?_⟩
  simpa only [lap, step, Visit.frame, Visit.boot, List.nil_append, List.append_nil] using
    (loaded.draw.seq exec).seq passed

private theorem travel (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    {caps : Caps} {vs : List (Visit I)} {before after : List Bool}
    (trace : Trace rh grh k I caps vs before after)
    (now : Bool) (prior : List TenScreenPrivateParityCm.Row) (rest : List Cell) :
    ∃ last used work, before = used ++ after ∧
      lap.Travel source (bank (station N now prior) (jobs ctx caps vs ++ rest) (TreeIO.tape (num N)))
        (bank (station N last (prior ++ rows vs)) rest (TreeIO.tape (num N))) used work := by
  induction trace generalizing now prior with
  | done bits =>
    refine ⟨now,[],0,rfl,?_⟩
    simp only [jobs, rows, ScheduledPrivateTraceCm.kept, List.flatMap_nil, List.filterMap_nil,
      List.map_nil, List.nil_append, List.append_nil]
    exact Draw.Runs.refl _ _
  | @step v vs before middle tail after eligible margin sample report later ih =>
    obtain ⟨used,work,split,one⟩ := visit_exec rh grh odd installed ctx key v eligible margin sample report now
      prior (jobs ctx caps vs ++ rest)
    obtain ⟨last,more,debit,suffix,next⟩ := ih v.response.isSome (prior ++ (kept v).toList)
    have pending : bank (station N now prior) (v.frame ctx caps ++ (jobs ctx caps vs ++ rest))
        (TreeIO.tape (num N)) source ≠ [] := by
      change (v.frame ctx caps ++ (jobs ctx caps vs ++ rest)) ≠ []
      simp [Visit.frame, rawFrame, List.append_assoc]
    have total := (one.travel pending).trans next
    refine ⟨last,used++more,work+2+debit,by rw [split,suffix,List.append_assoc],?_⟩
    rw [rows_cons, ← List.append_assoc]
    change lap.Travel source
      (bank (station N now prior) ((v.frame ctx caps ++ jobs ctx caps vs) ++ rest) (TreeIO.tape (num N))) _ _ _
    rwa [List.append_assoc]

theorem accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    {caps : Caps} {vs : List (Visit I)} {before after : List Bool}
    (trace : Trace rh grh k I caps vs before after) (now : Bool) (prior : List TenScreenPrivateParityCm.Row) :
    ∃ last used work, before = used ++ after ∧ block.Exec
      (bank (station N now prior) (jobs ctx caps vs) (TreeIO.tape (num N)))
      (bank (station N last (prior ++ rows vs)) [] (TreeIO.tape (num N))) used work := by
  obtain ⟨last,used,work,split,replay⟩ := travel rh grh odd installed ctx key trace now prior []
  rw [List.append_nil] at replay
  exact ⟨last,used,work+1,split,replay.exit rfl⟩

theorem factor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    {caps : Caps} {vs : List (Visit I)} {before middle after : List Bool}
    (trace : Trace rh grh k I caps vs before middle) (now : Bool) (prior : List TenScreenPrivateParityCm.Row)
    (J : Reduced N) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (d : ℕ) (got : BitTape.Private.Endpoint.result I J = .factor d) (rest : List Cell)
    (margin : BitXUncut.margin N ≤ after.length)
    (draw : NumericPrivateDrawCm.cursor rh grh k N middle = (some J, after)) :
    let tree := rawTree I ctx caps h b counts
    ∃ used work, before = used ++ after ∧ block.Exec
      (bank (station N now prior) (jobs ctx caps vs ++ (rawFrame tree ++ rest)) (TreeIO.tape (num N)))
      (bank (ScheduledPrivateFactorCm.foundStation N (discovered tree d) (prior ++ rows vs)) []
        (TreeIO.tape (num N))) used work := by
  intro tree
  obtain ⟨last,used,_,split,earlier⟩ := travel rh grh odd installed ctx key trace now prior (rawFrame tree ++ rest)
  let keptRows := prior ++ rows vs
  have loaded := reloadAt I ctx caps h b counts last keptRows rest
  obtain ⟨sampled,_,suffix,found⟩ := NumericFullPrivateSlotCm.factor rh grh odd installed ctx key
    I J caps h b counts eligible d got margin draw keptRows
  have mounted := runLink.drawRun found
    (m := bank (ScheduledChronologicalPrivateCm.initialBank ctx I caps h b counts keptRows) rest (TreeIO.tape (num N)))
    (s := bank (ScheduledPrivateFactorCm.foundStation N (discovered tree d) keptRows) rest (TreeIO.tape (num N)))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|b) x; cases x; cases b <;> rfl)
  have clear := finish_factor I ctx caps h b counts d keptRows rest
  have lastLap := (loaded.draw.seq mounted).seq clear
  rw [List.nil_append, List.append_nil] at lastLap
  have pending : bank (station N last keptRows) (rawFrame tree ++ rest) (TreeIO.tape (num N)) source ≠ [] := by
    change (rawFrame tree ++ rest) ≠ []
    simp [rawFrame, List.append_assoc]
  have final := earlier.trans (Draw.Block.Exec.travel (P := lap) lastLap pending)
  exact ⟨used++sampled,_,by rw [split,suffix,List.append_assoc],final.exit rfl⟩

end NumericFullPrivateTraceCm

#print axioms NumericFullPrivateTraceCm.same_matrix
#print axioms NumericFullPrivateTraceCm.accepted
#print axioms NumericFullPrivateTraceCm.factor
