module

public import ReachedRecoverStageCm
public import Wave3GCRTReducedSwitch
public import Wave3GCRTPhysicalCertificate
public import BitTapePrivateEndpoint
public import TenScreenLiveParityCm
import all BitTapePrivateEndpoint

@[expose] public section

/-! Verify the scalar obtained from each reached private class and
transport the resulting Brown class-fibre event to the compact flag. -/
noncomputable section
namespace ReachedCRTCompactCm

open BitTape BitXCode BitYCost
open KalaiClassLaw (Reduced disc)
open KalaiAcceptedIdeal (Accepted)
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open PrivateCanonicalProduct (PairCode)
open PrivateChronological (Row canonPair canonPair_norm)
open PrivateChronologicalAdaptive (Verified)
open PrivateVirtualUniform
open Wave3GCRTEndpointCertificate (Certificate Fibre absoluteSlot certificate_units)
open MainInternalChildLoop (Outcome)
open scoped Classical

set_option maxRecDepth 34000
set_option maxHeartbeats 6600000

variable {u v raw : ℕ} [Fact (2 < u)] [Fact (2 < v)]
variable {ends : Fin raw → Classes u v}

private theorem pairCast {d e : ℤ} (eq : d = e) (x : Accepted d) :
    PairCode.ofAccepted ((Equiv.cast (congrArg Accepted eq)) x) = PairCode.ofAccepted x := by
  cases eq
  rfl

theorem canonical_code (x : Reduced (u*v)) :
    PairCode.ofAccepted (canonPair (classEquiv x)) = PairCode.ofAccepted x := by
  rw [canonPair, Equiv.symm_apply_apply]
  exact pairCast (show disc (u*v) = PrivateChronological.orderDisc u v by
    dsimp [disc, PrivateChronological.orderDisc]
    ring) x

/-- Brown's reached reducer computes the scalar for the actual decoded
hidden class. The equality of the reached class and the fibre coordinate
is a statement about the private draw, independent of the smoothness tests. -/
theorem endpoint_verified (start hidden : Classes u v) (I J : Reduced (u*v))
    (startClass : classEquiv I = start) (hiddenClass : classEquiv J = hidden)
    (unit : IsUnit ((canonical start).norm : A u v)) (r : Row (u*v))
    (hit : Private.Endpoint.result I J = .accepted r) : Verified (canonPair start) (canonPair hidden) r := by
  have startPair : PairCode.ofAccepted I = PairCode.ofAccepted (canonPair start) := by
    rw [← startClass, canonical_code]
  have hiddenPair : PairCode.ofAccepted J = PairCode.ofAccepted (canonPair hidden) := by
    rw [← hiddenClass, canonical_code]
  have spec := PrivateChronologicalAdaptive.step_spec (canonPair start) (canonPair hidden)
    (by rwa [canonPair_norm])
  change PrivateChronological.step (u*v) (PairCode.ofAccepted I) (PairCode.ofAccepted J) = .accepted r at hit
  rw [startPair, hiddenPair] at hit
  rw [hit] at spec
  exact spec

/-- An accepted archive row records the actual rough class reached at its
raw slot. Screen retention does not change the endpoint or its scalar. -/
structure Captured (start : Classes u v) (t : Fibre start ends) where
  slot : Fin raw
  draw : Reduced (u*v)
  classAt : classEquiv draw = (t slot).val
  row : Row (u*v)
  reached : Private.Endpoint.result (classEquiv.symm start) draw = .accepted row

def archive {start : Classes u v} {t : Fibre start ends} (rs : List (Captured start t)) :
    List (ℕ × Row (u*v)) := rs.map (fun r => (r.slot.val,r.row))

def scalarAt {N : ℕ} (i : ℕ) : List (ℕ × Row N) → Option (ZMod N)
  | [] => none
  | p::ps => if p.1=i then some p.2.scalar else scalarAt i ps

private theorem lookup {N : ℕ} (rows : List (ℕ × Row N))
    (ascending : (rows.map Prod.fst).Pairwise (· < ·)) (p : ℕ × Row N) (present : p ∈ rows) :
    scalarAt p.1 rows = some p.2.scalar := by
  induction rows with
  | nil => cases present
  | cons a rs ih =>
    rcases List.mem_cons.mp present with here | later
    · subst a
      simp [scalarAt]
    · have order := List.pairwise_cons.mp ascending
      have ne : a.1 ≠ p.1 := Nat.ne_of_lt (order.1 _ (List.mem_map_of_mem later))
      rw [scalarAt, ite_eq_right ne]
      exact ih order.2 later

/-- The original row kept by the ten-screen writer contains the very
same scalar and can be read by its ordinary tree projection. -/
theorem retained_payload {N : ℕ} (r : Row N) (s : MainPrivateScreenReports.State r.endpoint.a) (ctx : T) :
    Within T.arg.snd.fst (.pair (TenScreenLiveParityCm.row r s).original ctx) (residue N r.scalar) 4 :=
  Within.arg.right.left

variable {S X : Type} [Fintype S]
variable (C : Certificate ends S)

private theorem returned (start : Classes u v) (t : Fibre start ends)
    (unblocked : ¬blocked start ends C.visited t) (records : List (Captured start t))
    (ascending : (records.map (fun r => r.slot.val)).Pairwise (· < ·))
    (seen : ∀ i : S, (C.source i).val ∈ records.map (fun r => r.slot.val)) :
    ((archive records).map Prod.fst).Pairwise (· < ·) ∧
    (∀ i : S, (C.source i).val ∈ (archive records).map Prod.fst) ∧
    (∀ p ∈ archive records, ∃ i : Fin raw, i.val=p.1 ∧ Verified (canonPair start) (canonPair (t i).val) p.2) ∧
    ∀ p ∈ archive records, scalarAt p.1 (archive records) = some p.2.scalar := by
  have ordered : ((archive records).map Prod.fst).Pairwise (· < ·) := by
    simpa only [archive, List.map_map, Function.comp_def] using ascending
  refine ⟨ordered, ?_, ?_, lookup _ ordered⟩
  · simpa only [archive, List.map_map, Function.comp_def] using seen
  · intro p present
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp present
    exact ⟨r.slot, rfl, endpoint_verified start (t r.slot).val (classEquiv.symm start) r.draw
      (classEquiv.apply_symm_apply start) r.classAt (certificate_units C start t unblocked).1 r.row r.reached⟩

def compactWin (m : Store ReachedRecoverStageCm.Tape Cell) : Prop :=
  (m (.inl .flag)).head? = some (.bit true)

theorem flag_eq (N : ℕ) (d : Option ℕ) (p : Store ReachedRecoverStageCm.Pub Cell)
    (f : Store ReachedRecoverStageCm.Itinerary Cell) :
    compactWin (ReachedRecoverStageCm.done N d p f) ↔ d.isSome := by
  change ([Cell.bit d.isSome] : List Cell).head? = some (.bit true) ↔ _
  simp

variable [NeZero (u*v)]


open Wave3GCRTPhysicalCertificate (privateSelection slotOf)
open SparseSequentialProducts (coordinates)

omit [NeZero (u*v)] in
/-- The coordinates actually emitted by the sparse solver select the
private raw slots of the CRT certificate, in their chronological order. -/
theorem table_certificate (table : List (List ℕ)) (privateRow : Fin table.length → Bool)
    (unmarked : Fin table.length → List ℕ)
    (written : ∀ i, table.get i = PrivateParityColumnCm.tags (privateRow i) (unmarked i))
    (mark : Fin table.length) (isPrivate : privateRow mark = true)
    (dep : Fin table.length → ZMod 2) (marked : dep mark = 1)
    (kernel : (PrivateLedgerColumnCm.matrix table).transpose.mulVec dep = 0)
    (rawSlot : Fin table.length → Fin raw)
    (unique : Set.InjOn rawSlot {i | privateRow i = true})
    (chronology : ∀ {i j}, i < j → privateRow i = true → privateRow j = true → (rawSlot i).val < (rawSlot j).val)
    (visited : Finset (Fin raw)) (covered : ∀ i, privateRow i = true → rawSlot i ∈ visited)
    (pub : A u v) (square : pub^2 = ∏ i : ↥(privateSelection privateRow dep),
      ((canonical (ends (rawSlot i.val))).norm : A u v)) :
    let selected := (SelectedRationalRootsCm.chosen (List.finRange table.length) (some (coordinates dep))).filterMap
      (slotOf privateRow rawSlot)
    ∃ cert : Certificate ends (↥(privateSelection privateRow dep)),
      cert.publicRoot = pub ∧ cert.visited = visited ∧ selected.Pairwise (· < ·) ∧
      ∀ k, k ∈ selected ↔ ∃ i, absoluteSlot cert i = k := by
  intro selected
  obtain ⟨cert, root, seen, slots⟩ := Wave3GCRTPhysicalCertificate.marked_certificate table privateRow unmarked written
    mark isPrivate dep marked kernel rawSlot unique visited covered pub square
  refine ⟨cert,root,seen,Wave3GCRTPhysicalCertificate.chosen_slots_ordered privateRow dep rawSlot _ rfl chronology,?_⟩
  intro k
  have selectedAt := Wave3GCRTPhysicalCertificate.chosen_slots privateRow dep rawSlot _ rfl k
  simpa only [selected,absoluteSlot,slots] using selectedAt

/-- Read the compact flag after the actual recover stage. The finite
half-rate is for hidden class witnesses of this fixed public selection.
The accepted rows give the exact private scalar certificate. -/
theorem compact_half (start : Classes u v) [Fintype (Fibre start ends)] [Nonempty (Fibre start ends)]
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (budget : ℕ)
    (rows : List X) (slot : X → Option ℕ) (reply : Pick.Answer)
    (early : Fibre start ends → Prop) (records : ∀ t : Fibre start ends, List (Captured start t))
    (covered : ∀ t, blocked start ends C.visited t → early t)
    (ordered : ((SelectedRationalRootsCm.chosen rows reply).filterMap slot).Pairwise (· < ·))
    (exactSlots : ∀ a, a ∈ ((SelectedRationalRootsCm.chosen rows reply).filterMap slot) ↔
      ∃ i : S, absoluteSlot C i = a)
    (ascending : ∀ t, ¬ early t → ((records t).map (fun r => r.slot.val)).Pairwise (· < ·))
    (seen : ∀ t, ¬ early t → ∀ i : S, (C.source i).val ∈ (records t).map (fun r => r.slot.val))
    (out : Fibre start ends → Store ReachedRecoverStageCm.Tape Cell)
    (earlyReturn : ∀ t, early t → compactWin (out t))
    (liveReturn : ∀ t, ¬ early t →
      let scalar i := scalarAt i (archive (records t))
      let root := SelectedRationalRootsCm.privateRoot ((canonPair start).a : ZMod (u*v))
        (rows.map (fun row => (slot row).bind scalar)) reply
      let result := MultiFieldFactorCm.result budget root (.row C.publicRoot)
      ∃ p f, out t = ReachedRecoverStageCm.done (u*v) result p f) :
    (1:ℝ)/2 ≤ prob (fun t => compactWin (out t)) := by
  let a t := archive (records t)
  let s t i := scalarAt i (a t)
  have lower := Wave3GCRTReducedSwitch.selected_half C start odd cop budget rows slot reply early a s
    covered ordered exactSlots (fun t live => returned C start t (fun blocked => live (covered t blocked))
      (records t) (ascending t live) (seen t live))
  refine lower.trans (prob_mono (fun t got => ?_))
  by_cases h : early t
  · exact earlyReturn t h
  · obtain ⟨p, f, equal⟩ := liveReturn t h
    rw [equal, flag_eq]
    exact got.resolve_left h


/-- Obtain the live compact return from the physical row branch. The
rational multiplier comes from the published tree reply and the original
sparse reply still selects the field itinerary. -/
theorem live_exec {N : ℕ} [NeZero N] {rs : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (width budget tick : ℕ) (jobs : List (AlignedItineraryCm.Job N rs reply))
    (a privateRoot pub : ZMod N) (big : 1 < N) (scratch : ReachedRecoverStageCm.Scratch)
    (before : Store SolverSignedJoinCm.Tape Cell)
    (answer : before (.inl SolverItineraryJoinCm.sparseAnswer) = Validate.binary width reply)
    (recovered : MultiFieldFoldCm.outcome budget (jobs.reverse.map AlignedItineraryCm.Job.packet) a = .row pub) :
    let p := ReachedRationalPortCm.published before (ReachedRationalPortCm.output (.row a) tick)
    let result := MultiFieldFactorCm.result budget privateRoot (.row pub)
    ∃ out cost,
      ReachedRecoverStageCm.block.Exec
        (ReachedRecoverStageCm.bank (ReachedRecoverStageCm.initial N scratch) p
          (ReachedRecoverStageCm.parked (ReachedRecoverStageCm.fieldInput width jobs privateRoot a))) out cost ∧
      (∃ p' f', out = ReachedRecoverStageCm.done N result p' f') ∧
      ∀ d, result = some d → BitXHeap.Safe N d := by
  intro p result
  have value := ReachedRationalPortCm.published_number before (.row a) tick
  have tag := ReachedRationalPortCm.published_tag before (.row a) tick
  obtain ⟨carry, ran, safe⟩ := ReachedRecoverStageCm.row_exec width budget jobs privateRoot a big scratch p
    answer value tag
  rw [recovered] at ran safe
  exact ⟨_, _, ran, ⟨_, _, rfl⟩, safe⟩

/-- Couple a reached compact observation to the class-fibre decoder on
the original stream. The stated retention inequality is the only
change of measure at this port. -/
theorem charged_stream {Ω : Type} [Fintype Ω] (r : ℝ) (nonnegative : 0 ≤ r)
    (wins : Ω → Prop) (half : (1:ℝ)/2 ≤ prob wins) (decode : Stream → Option Ω)
    (output : Stream → Store ReachedRecoverStageCm.Tape Cell)
    (retained : r * prob wins ≤ BitZFair.law.real {w | ∃ t, decode w = some t ∧ wins t})
    (realized : ∀ w, (∃ t, decode w = some t ∧ wins t) → compactWin (output w)) :
    r/2 ≤ BitZFair.law.real {w | compactWin (output w)} := by
  have charge := mul_le_mul_of_nonneg_left half nonnegative
  rw [mul_one_div] at charge
  exact charge.trans (retained.trans (MeasureTheory.measureReal_mono realized))

end ReachedCRTCompactCm

#print axioms ReachedCRTCompactCm.endpoint_verified
#print axioms ReachedCRTCompactCm.retained_payload
#print axioms ReachedCRTCompactCm.compact_half
#print axioms ReachedCRTCompactCm.charged_stream

#print axioms ReachedCRTCompactCm.live_exec

#print axioms ReachedCRTCompactCm.table_certificate
