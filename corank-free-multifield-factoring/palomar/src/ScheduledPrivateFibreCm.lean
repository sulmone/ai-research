module

public import ScheduledPrivateTraceCm
public import ReachedCRTCompactCm
public import Batteries.Tactic.OpenPrivate
import all ReachedCRTCompactCm

@[expose] public section

/-! A retained row indexes its original draw slot. This index follows the
physical tape through skipped rows and gives coverage of selected raw slots. -/
noncomputable section
namespace ScheduledPrivateFibreCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open ScheduledPrivateTraceCm (Visit kept)
open Wave3GCRTEndpointCertificate (Fibre Certificate)
open private lookup from ReachedCRTCompactCm

set_option maxRecDepth 30000
set_option maxHeartbeats 400000

variable {N k : ℕ} {I : Reduced N}

def exposed (vs : List (Visit I)) : List (Fin vs.length × TenScreenPrivateParityCm.Row) :=
  (List.finRange vs.length).filterMap fun i => ((vs.get i).kept).map fun row => (i,row)

private theorem listOfGets (vs : List (Visit I)) :
    (List.finRange vs.length).map vs.get = vs := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem exposed_rows (vs : List (Visit I)) : (exposed vs).map Prod.snd = kept vs := by
  calc
    _ = (List.finRange vs.length).filterMap (fun i => (vs.get i).kept) := by
      simp only [exposed, List.map_filterMap, Option.map_map]
      simp only [Function.comp_def, Option.map_id_fun', id_eq]
    _ = ((List.finRange vs.length).map vs.get).filterMap Visit.kept := by
      simp only [List.filterMap_map, Function.comp_def]
    _ = kept vs := by rw [listOfGets]; rfl

theorem exposed_order (vs : List (Visit I)) :
    (exposed vs).Pairwise fun a b => a.1 < b.1 := by
  apply List.Pairwise.filterMap _ _ ((List.sortedLT_finRange vs.length).pairwise)
  intro i j next a ha b hb
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨_, _, e'⟩ := Option.map_eq_some_iff.mp hb
  subst a b
  exact next

def position (vs : List (Visit I)) (i : Fin (kept vs).length) : Fin (exposed vs).length :=
  ⟨i.val, by
    exact i.isLt.trans_eq (by
      simpa only [List.length_map] using (congrArg List.length (exposed_rows vs)).symm)⟩

def rawSlot (vs : List (Visit I)) (i : Fin (kept vs).length) : Fin vs.length :=
  ((exposed vs).get (position vs i)).1

theorem rawSlot_strict (vs : List (Visit I)) : StrictMono (rawSlot vs) := by
  intro i j ordered
  have h := List.pairwise_iff_getElem.mp (exposed_order vs)
    i.val j.val (position vs i).isLt (position vs j).isLt ordered
  change ((exposed vs)[i.val]'(position vs i).isLt).1.val <
    ((exposed vs)[j.val]'(position vs j).isLt).1.val
  exact h

theorem row_at (vs : List (Visit I)) (i : Fin (kept vs).length) :
    (vs.get (rawSlot vs i)).kept = some ((kept vs).get i) := by
  let p := (exposed vs).get (position vs i)
  have existsRow : ∃ j, ((vs.get j).kept).map (fun r => (j,r)) = some p := by
    obtain ⟨j, _, e⟩ := List.mem_filterMap.mp (List.get_mem (exposed vs) (position vs i))
    exact ⟨j,e⟩
  obtain ⟨j, eq⟩ := existsRow
  obtain ⟨row, response, pair⟩ := Option.map_eq_some_iff.mp eq
  have rowEq : p.2 = (kept vs).get i := by
    have read (l : List TenScreenPrivateParityCm.Row) (same : l = kept vs) :
        l[i.val]'(by simpa only [same] using i.isLt) = (kept vs).get i := by
      subst l
      rfl
    have found := read _ (exposed_rows vs)
    change ((exposed vs)[i.val]'(position vs i).isLt).2 = (kept vs).get i
    rw [List.getElem_map] at found
    exact found
  have address : j = rawSlot vs i := congrArg Prod.fst pair
  rw [← address, response]
  exact congrArg some ((congrArg Prod.snd pair).trans rowEq)

theorem row_on_tape (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    {caps : MainPrivateScreenScan.Caps} {vs : List (Visit I)} {before after : List Bool}
    (trace : ScheduledPrivateTraceCm.Trace rh grh k I caps vs before after) (i : Fin (kept vs).length) :
    let v := vs.get (rawSlot vs i)
    ∃ consumed input middle tail report, before = consumed ++ input ∧
      BitTape.Private.DrawCode.cursor rh grh k N input = (some v.draw, middle) ∧
      ConfigurablePrivateScreensCm.scan rh grh N (List.ofFn (TenScreenNumericCm.window N))
        (MainPrivateScreenReports.initial v.row.endpoint.a v.positive) middle = some (some report, tail) ∧
      (kept vs).get i = TenScreenLiveParityCm.row v.row report := by
  obtain ⟨consumed,input,middle,tail,bits,draw,screen⟩ :=
    ScheduledPrivateTraceCm.reached_draw rh grh odd installed ctx key trace (rawSlot vs i)
  have good := row_at vs i
  obtain ⟨report,retained,written⟩ := Option.map_eq_some_iff.mp good
  rw [retained] at screen
  exact ⟨consumed,input,middle,tail,report,bits,draw,screen,written.symm⟩

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] {I₀ : Reduced (u*v)}

def captures (vs : List (Visit I₀)) {ends : Fin vs.length → Classes u v} (start : Classes u v)
    (initial : classEquiv I₀ = start) (t : Fibre start ends)
    (classes : ∀ i, classEquiv (vs.get i).draw = (t i).val) :
    List (ReachedCRTCompactCm.Captured start t) :=
  (exposed vs).map fun p =>
    ReachedCRTCompactCm.Captured.mk (u := u) (v := v) (raw := vs.length) (ends := ends)
      (start := start) (t := t) p.1 (vs.get p.1).draw (by exact classes p.1) (vs.get p.1).row (by
        rw [← initial, Equiv.symm_apply_apply]
        exact (vs.get p.1).endpoint)

theorem captures_order (vs : List (Visit I₀)) {ends : Fin vs.length → Classes u v} (start : Classes u v)
    (initial : classEquiv I₀ = start) (t : Fibre start ends)
    (classes : ∀ i, classEquiv (vs.get i).draw = (t i).val) :
    ((captures vs start initial t classes).map (fun r => r.slot.val)).Pairwise (· < ·) := by
  rw [captures, List.map_map]
  exact List.Pairwise.map _ (fun _ _ h => h) (exposed_order vs)

theorem captures_cover (vs : List (Visit I₀)) {ends : Fin vs.length → Classes u v} (start : Classes u v)
    (initial : classEquiv I₀ = start) (t : Fibre start ends)
    (classes : ∀ i, classEquiv (vs.get i).draw = (t i).val)
    (i : Fin (kept vs).length) :
    ∃ r ∈ captures vs start initial t classes, r.slot = rawSlot vs i ∧
      r.draw = (vs.get (rawSlot vs i)).draw ∧ r.row = (vs.get (rawSlot vs i)).row := by
  let p := (exposed vs).get (position vs i)
  apply Exists.intro _
  refine ⟨List.mem_map.mpr ⟨p, List.get_mem _ _, rfl⟩, rfl, rfl, rfl⟩

theorem certificate_covered {S : Type} [Fintype S] (vs : List (Visit I₀)) {ends : Fin vs.length → Classes u v}
    (start : Classes u v) (initial : classEquiv I₀ = start) (t : Fibre start ends)
    (classes : ∀ i, classEquiv (vs.get i).draw = (t i).val)
    (cert : Certificate ends S) (selected : S → Fin (kept vs).length)
    (sources : ∀ i, cert.source i = rawSlot vs (selected i)) :
    ∀ i, (cert.source i).val ∈ (captures vs start initial t classes).map (fun r => r.slot.val) := by
  intro i
  obtain ⟨r, mem, eq, _, _⟩ := captures_cover vs start initial t classes (selected i)
  exact List.mem_map.mpr ⟨r,mem,congrArg Fin.val (eq.trans (sources i).symm)⟩

/-- The scalar queried by the compact CRT theorem is the original
scalar of the selected, actually written private row. -/
theorem captured_scalar_at (vs : List (Visit I₀)) {ends : Fin vs.length → Classes u v}
    (start : Classes u v) (initial : classEquiv I₀ = start) (t : Fibre start ends)
    (classes : ∀ i, classEquiv (vs.get i).draw = (t i).val)
    (i : Fin (kept vs).length) :
    ReachedCRTCompactCm.scalarAt (rawSlot vs i).val
      (ReachedCRTCompactCm.archive (captures vs start initial t classes)) =
      some (vs.get (rawSlot vs i)).row.scalar := by
  obtain ⟨r, present, slot, _, row⟩ := captures_cover vs start initial t classes i
  have ascending := captures_order vs start initial t classes
  have replay := lookup (ReachedCRTCompactCm.archive (captures vs start initial t classes))
    (by simpa only [ReachedCRTCompactCm.archive, List.map_map, Function.comp_def] using ascending)
    (r.slot.val, r.row) (List.mem_map.mpr ⟨r, present, rfl⟩)
  simpa only [slot, row] using replay

/-- The endpoint-class array derived from an actual run has a witness
in the CRT fibre given by its decoded raw draws. -/
def endpointClass (vs : List (Visit I₀)) (i : Fin vs.length) : Classes u v :=
  classEquiv I₀ * classEquiv (vs.get i).draw ^ 2

def observedFibre (vs : List (Visit I₀)) : Fibre (classEquiv I₀) (endpointClass vs) :=
  fun i => ⟨classEquiv (vs.get i).draw, by
    change (canonical (classEquiv I₀)).classOf * _ =
      (canonical (endpointClass vs i)).classOf
    rw [canonical_represents, canonical_represents]
    rfl⟩

theorem endpoint_written (vs : List (Visit I₀)) (i : Fin vs.length)
    (unit : IsUnit ((canonical (classEquiv I₀)).norm : A u v)) :
    (vs.get i).row.endpoint =
      PrivateCanonicalProduct.PairCode.ofAccepted (PrivateChronological.canonPair (endpointClass vs i)) := by
  have reached := ReachedCRTCompactCm.endpoint_verified (classEquiv I₀) (classEquiv (vs.get i).draw)
    I₀ (vs.get i).draw rfl rfl unit (vs.get i).row (vs.get i).endpoint
  simpa only [PrivateChronologicalAdaptive.endPair, PrivateChronological.canonPair_class, endpointClass]
    using reached.1

end ScheduledPrivateFibreCm

#print axioms ScheduledPrivateFibreCm.rawSlot_strict
#print axioms ScheduledPrivateFibreCm.row_on_tape
#print axioms ScheduledPrivateFibreCm.captures_cover
#print axioms ScheduledPrivateFibreCm.certificate_covered
#print axioms ScheduledPrivateFibreCm.endpoint_written
#print axioms ScheduledPrivateFibreCm.captured_scalar_at
