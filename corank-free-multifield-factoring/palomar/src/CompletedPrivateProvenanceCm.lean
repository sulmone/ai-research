module

public import CompletedPrivatePrefixCm
public import ScheduledPrivateFibreCm

public section

/-! Reindex the completed physical private prefix after erasure. Every
completed row keeps the original raw draw address and scalar. -/
noncomputable section
namespace CompletedPrivateProvenanceCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open KalaiCompositeRow RamifiedTranslation
open ScheduledPrivateTraceCm (Visit kept)
open ScheduledPrivateFibreCm (exposed exposed_rows exposed_order)
open CompletedPrivatePrefixCm (Entry)
abbrev PrivateRow := CompletedPrivatePrefixCm.Row
open Wave3GCRTEndpointCertificate (Certificate Fibre)

set_option maxRecDepth 28000
set_option maxHeartbeats 550000

variable {N k : ℕ} {I : Reduced N}

@[expose] def entries (vs : List (Visit I)) (complete : Fin vs.length → Bool) : List Entry :=
  (exposed vs).map fun p => (p.2, complete p.1)

@[expose] def survivors (vs : List (Visit I)) (complete : Fin vs.length → Bool) :=
  (exposed vs).filter fun p => complete p.1

@[expose] def rows (vs : List (Visit I)) (complete : Fin vs.length → Bool) :=
  (survivors vs complete).map Prod.snd

theorem source_rows (vs : List (Visit I)) (complete : Fin vs.length → Bool) :
    CompletedPrivatePrefixCm.allRows (entries vs complete) = kept vs := by
  simpa only [CompletedPrivatePrefixCm.allRows, entries, List.map_map, Function.comp_def] using exposed_rows vs

theorem completed_rows (vs : List (Visit I)) (complete : Fin vs.length → Bool) :
    CompletedPrivatePrefixCm.retained (entries vs complete) = rows vs complete := by
  simp only [CompletedPrivatePrefixCm.retained, entries, rows, survivors, List.filter_map, List.map_map, Function.comp_def]

theorem physical (vs : List (Visit I)) (complete : Fin vs.length → Bool) :
    let completed := rows vs complete
    CompletedPrivatePrefixCm.block.Exec
      (CompletedPrivatePrefixCm.bank (ChronologicalPrivateSlotCm.privateStream (kept vs)).reverse []
        (CompletedPrivatePrefixCm.decisionBits (entries vs complete)) 0)
      (CompletedPrivatePrefixCm.bank (ChronologicalPrivateSlotCm.privateStream completed).reverse [] []
        completed.length) [] (CompletedPrivatePrefixCm.price (entries vs complete)) := by
  simpa only [CompletedPrivatePrefixCm.input, CompletedPrivatePrefixCm.output, source_rows, completed_rows] using
    CompletedPrivatePrefixCm.exec (entries vs complete)

private theorem exposed_iff (vs : List (Visit I)) (i : Fin vs.length) (row : PrivateRow) :
    (i,row) ∈ exposed vs ↔ (vs.get i).kept = some row := by
  constructor
  · intro present
    obtain ⟨j, _, h⟩ := List.mem_filterMap.mp present
    obtain ⟨r, yes, pair⟩ := Option.map_eq_some_iff.mp h
    cases pair
    exact yes
  · intro hit
    exact List.mem_filterMap.mpr ⟨i, List.mem_finRange _, by simp only [hit, Option.map_some]⟩

theorem survives_iff (vs : List (Visit I)) (complete : Fin vs.length → Bool)
    (i : Fin vs.length) (row : PrivateRow) :
    (i,row) ∈ survivors vs complete ↔ (vs.get i).kept = some row ∧ complete i = true := by
  rw [survivors, List.mem_filter, exposed_iff]

private def position (vs : List (Visit I)) (complete : Fin vs.length → Bool)
    (i : Fin (rows vs complete).length) : Fin (survivors vs complete).length :=
  ⟨i.val, by simpa only [rows, List.length_map] using i.isLt⟩

private def selected (vs : List (Visit I)) (complete : Fin vs.length → Bool)
    (i : Fin (rows vs complete).length) :=
  (survivors vs complete).get (position vs complete i)

def rawSlot (vs : List (Visit I)) (complete : Fin vs.length → Bool)
    (i : Fin (rows vs complete).length) : Fin vs.length := (selected vs complete i).1

theorem rawSlot_strict (vs : List (Visit I)) (complete : Fin vs.length → Bool) :
    StrictMono (rawSlot vs complete) := by
  intro i j less
  have ordered : (survivors vs complete).Pairwise (fun a b => a.1 < b.1) :=
    (exposed_order vs).filter (fun p : Fin vs.length × PrivateRow => complete p.1)
  have h := List.pairwise_iff_getElem.mp ordered
    i.val j.val (position vs complete i).isLt (position vs complete j).isLt less
  exact h

theorem at_slot (vs : List (Visit I)) (complete : Fin vs.length → Bool)
    (i : Fin (rows vs complete).length) :
    (vs.get (rawSlot vs complete i)).kept = some ((rows vs complete).get i) ∧
      complete (rawSlot vs complete i) = true := by
  let p := selected vs complete i
  have mem : p ∈ survivors vs complete := List.get_mem _ _
  have yes := (survives_iff vs complete p.1 p.2).mp (by simpa only [Prod.eta] using mem)
  have rowEq : (rows vs complete).get i = p.2 := by
    have hi : i.val < ((survivors vs complete).map Prod.snd).length := i.isLt
    change ((survivors vs complete).map Prod.snd)[i.val]'hi =
      ((survivors vs complete)[i.val]'(position vs complete i).isLt).2
    exact List.getElem_map Prod.snd
  exact ⟨by rw [rowEq]; exact yes.1, yes.2⟩

theorem reached_row (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    {caps : MainPrivateScreenScan.Caps} {vs : List (Visit I)} {before after : List Bool}
    (trace : ScheduledPrivateTraceCm.Trace rh grh k I caps vs before after)
    (complete : Fin vs.length → Bool) (i : Fin (rows vs complete).length) :
    let v := vs.get (rawSlot vs complete i)
    ∃ consumed input middle tail report, before = consumed ++ input ∧
      BitTape.Private.DrawCode.cursor rh grh k N input = (some v.draw, middle) ∧
      ConfigurablePrivateScreensCm.scan rh grh N (List.ofFn (TenScreenNumericCm.window N))
        (MainPrivateScreenReports.initial v.row.endpoint.a v.positive) middle = some (some report, tail) ∧
      (rows vs complete).get i = TenScreenLiveParityCm.row v.row report := by
  obtain ⟨consumed,input,middle,tail,bits,draw,screen⟩ :=
    ScheduledPrivateTraceCm.reached_draw rh grh odd installed ctx key trace (rawSlot vs complete i)
  obtain ⟨report,retained,written⟩ := Option.map_eq_some_iff.mp (at_slot vs complete i).1
  rw [retained] at screen
  exact ⟨consumed,input,middle,tail,report,bits,draw,screen,written.symm⟩

/-- A per-tag certificate view determines the same decisions once all
factor tags in each reached row have been checked. -/
@[expose] def fromTags (vs : List (Visit I)) (witness : ℕ → Bool) (i : Fin vs.length) : Bool :=
  (((vs.get i).kept).map (fun row => row.factors.all (fun factor => witness factor.1))).getD false

theorem all_tags (vs : List (Visit I)) (witness : ℕ → Bool) (i : Fin vs.length) (row : PrivateRow) :
    (i,row) ∈ survivors vs (fromTags vs witness) ↔
      (vs.get i).kept = some row ∧ ∀ tag ∈ row.factors, witness tag.1 = true := by
  rw [survives_iff, fromTags]
  constructor
  · rintro ⟨h, certified⟩
    rw [h] at certified
    exact ⟨h, List.all_eq_true.mp certified⟩
  · rintro ⟨h, every⟩
    exact ⟨h, by rw [h]; exact List.all_eq_true.mpr every⟩

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] {I₀ : Reduced (u*v)}

theorem certificate_covered (vs : List (Visit I₀)) {ends : Fin vs.length → Classes u v}
    (start : Classes u v) (initial : classEquiv I₀ = start) (t : Fibre start ends)
    (classes : ∀ i, classEquiv (vs.get i).draw = (t i).val)
    (complete : Fin vs.length → Bool) {S : Type} [Fintype S] (cert : Certificate ends S)
    (choose : S → Fin (rows vs complete).length)
    (sources : ∀ i, cert.source i = rawSlot vs complete (choose i)) :
    ∀ i, (cert.source i).val ∈
      (ScheduledPrivateFibreCm.captures vs start initial t classes).map (fun r => r.slot.val) := by
  intro i
  have p := at_slot vs complete (choose i)
  have present := (exposed_iff vs _ _).mpr p.1
  rw [ScheduledPrivateFibreCm.captures, List.map_map, sources i]
  exact List.mem_map.mpr ⟨_, present, rfl⟩

end CompletedPrivateProvenanceCm

#print axioms CompletedPrivateProvenanceCm.physical
#print axioms CompletedPrivateProvenanceCm.rawSlot_strict
#print axioms CompletedPrivateProvenanceCm.reached_row
#print axioms CompletedPrivateProvenanceCm.all_tags
#print axioms CompletedPrivateProvenanceCm.certificate_covered
