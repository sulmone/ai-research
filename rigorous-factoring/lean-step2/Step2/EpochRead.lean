import Step2.Hypotheses
import Step2.Tape

/-!
# Step 2, phase B1: the fine-grid epoch reads a bounded tape prefix

Every capped stage of `Program.lean` (elliptic trials and trees, private screens, probes,
shape attempts, top requests, the Wiedemann kernel and the epoch glue) is a finite-read program
whenever the cited stages are. The cited stages are finite-read by H11 `finiteRead`.
-/

namespace Step2.Program

open Step2 Prog Step2.Hyp

/-- A small tactic for straight-line programs: bind, pure, coins, charges, branches. -/
macro "finite_read" : tactic => `(tactic| (repeat' (first
   | (split)
   | (with_reducible exact Prog.finiteRead_pure _)
   | assumption
   | exact Prog.finiteRead_coin
   | exact Prog.finiteRead_bits _
   | exact Prog.finiteRead_charge _ _
   | (refine Prog.finiteRead_bind ?_ (fun _ => ?_))
   | (apply_assumption)
   | (dsimp only))))

theorem fr_ecmTrial (a z : ℕ) : (ecmTrial a z).FiniteRead := by
  unfold ecmTrial
  refine finiteRead_bind (finiteRead_bits _) fun A => ?_
  refine finiteRead_bind (finiteRead_bits _) fun x0 => ?_
  refine finiteRead_bind (finiteRead_bits _) fun y0 => ?_
  refine finiteRead_ite _ (finiteRead_pure _) ?_
  refine finiteRead_ite _ (finiteRead_pure _) ?_
  refine finiteRead_ite _ (finiteRead_pure _) ?_
  split <;> exact finiteRead_pure _

theorem fr_ecmTree (tag : ChargeTag) (z trials : ℕ) :
    ∀ fuel l acc, (ecmTree tag z trials fuel l acc).FiniteRead
  | 0, _, _ => by unfold ecmTree; exact finiteRead_pure _
  | _ + 1, [], _ => by unfold ecmTree; exact finiteRead_pure _
  | fuel + 1, c :: rest, acc => by
    have ih := fr_ecmTree tag z trials fuel
    unfold ecmTree
    refine finiteRead_bind (finiteRead_charge _ _) fun _ => ?_
    refine finiteRead_ite _ (ih _ _) ?_
    refine finiteRead_ite _ (ih _ _) ?_
    split
    · exact ih _ _
    · split
      · exact ih _ _
      · refine finiteRead_bind (finiteRead_repeatCap
          (finiteRead_bind (finiteRead_charge _ _) fun _ => fr_ecmTrial _ _) _) fun res => ?_
        split
        · exact ih _ _
        · exact ih _ _

theorem fr_privateScreen (S : Stages) (a : ℕ) (h : Fin Ledger.m) (pub : ShapePublic) :
    (privateScreen S a h pub).FiniteRead := by
  unfold privateScreen
  exact finiteRead_bind (fr_ecmTree _ _ _ _ _ _) fun _ =>
    finiteRead_bind (fr_ecmTree _ _ _ _ _ _) fun _ => finiteRead_pure _

theorem fr_screenAll (S : Stages) (a : ℕ) (pub : ShapePublic) :
    ∀ hs, (screenAll S a pub hs).FiniteRead
  | [] => by unfold screenAll; exact finiteRead_pure _
  | h :: hs => by
    have ih := fr_screenAll S a pub hs
    unfold screenAll
    refine finiteRead_bind (fr_privateScreen S a h pub) fun r => ?_
    refine finiteRead_ite _ ?_ (finiteRead_pure _)
    refine finiteRead_bind ih fun o => ?_
    split <;> exact finiteRead_pure _

theorem fr_randVec (h : ℕ) : (randVec h).FiniteRead := by
  unfold randVec; finite_read

theorem fr_observers (h : ℕ) : ∀ k, (observers h k).FiniteRead
  | 0 => by unfold observers; finite_read
  | k + 1 => by
    have := fr_observers h k
    have := fr_randVec h
    unfold observers; finite_read

theorem fr_wiedemann (n : ℕ) (M : SparseF2) : (wiedemann n M).FiniteRead := by
  have := fr_observers M.h
  have := fr_randVec M.h
  unfold wiedemann
  finite_read

section Stages

variable (S : Stages) {valid : ℕ → FieldData → PublicRow → Prop} (hc : StageContracts S valid)
include hc

/-- A band index, for extracting single fields of `finiteRead`. -/
def band0 : Fin Ledger.m := ⟨0, by unfold Ledger.m; positivity⟩

theorem fr_rawField (a : ℕ) : (S.rawField a).FiniteRead :=
  (hc.finiteRead a ⟨0, 0, 0, []⟩ band0 0 [] [] []).1
theorem fr_acceptField (a : ℕ) (F : FieldData) : (S.acceptField a F).FiniteRead :=
  (hc.finiteRead a F band0 0 [] [] []).2.1
theorem fr_probeSample (a : ℕ) (F : FieldData) : (S.probeSample a F).FiniteRead :=
  (hc.finiteRead a F band0 0 [] [] []).2.2.1
theorem fr_drawShape (a : ℕ) (F : FieldData) : (S.drawShape a F).FiniteRead :=
  (hc.finiteRead a F band0 0 [] [] []).2.2.2.1
theorem fr_topRequest (a : ℕ) (F : FieldData) (h : Fin Ledger.m) (p : ℕ) :
    (S.topRequest a F h p).FiniteRead :=
  (hc.finiteRead a F h p [] [] []).2.2.2.2.1
theorem fr_assemble (a : ℕ) (F : FieldData) (probes : List Probe) (pubs : List PublicRow) :
    (S.assemble a F probes pubs).FiniteRead :=
  (hc.finiteRead a F band0 0 probes pubs []).2.2.2.2.2.1
theorem fr_liftRoot (a : ℕ) (F : FieldData) (pubs : List PublicRow) (dep : List ℕ) :
    (S.liftRoot a F pubs dep).FiniteRead :=
  (hc.finiteRead a F band0 0 [] pubs dep).2.2.2.2.2.2

theorem fr_buildProbes (a : ℕ) (F : FieldData) :
    ∀ k acc, (buildProbes S a F k acc).FiniteRead
  | 0, acc => by unfold buildProbes; exact finiteRead_pure _
  | k + 1, acc => by
    have ih := fr_buildProbes a F k
    unfold buildProbes
    refine finiteRead_ite _ (finiteRead_pure _) ?_
    exact finiteRead_andThen (fr_probeSample S hc a F) fun _ => ih _

theorem fr_descend (a : ℕ) (F : FieldData) (pub : ShapePublic) :
    ∀ ps ts, (descend S a F pub ps ts).FiniteRead
  | [], ts => by unfold descend; exact finiteRead_pure _
  | (h, p) :: rest, ts => by
    have ih := fr_descend a F pub rest
    unfold descend
    exact finiteRead_andThen (fr_topRequest S hc a F h p) fun t => ih _

theorem fr_collectRows (a : ℕ) (F : FieldData) :
    ∀ k acc, (collectRows S a F k acc).FiniteRead
  | 0, acc => by unfold collectRows; exact finiteRead_pure _
  | k + 1, acc => by
    have ih := fr_collectRows a F k
    unfold collectRows
    refine finiteRead_ite _ (finiteRead_pure _) ?_
    refine finiteRead_bind (finiteRead_charge _ _) fun _ => ?_
    refine finiteRead_bind (fr_drawShape S hc a F) fun r => ?_
    split
    · exact finiteRead_pure _
    · exact ih _
    · refine finiteRead_bind (fr_screenAll S a _ _) fun o => ?_
      split
      · exact ih _
      · refine finiteRead_bind (finiteRead_charge _ _) fun _ => ?_
        refine finiteRead_bind (fr_descend S hc a F _ _ _) fun r => ?_
        split
        · exact finiteRead_pure _
        · exact ih _
        · exact ih _

/-- **B1.** The fine-grid epoch reads a bounded tape prefix at every cursor. -/
theorem fr_fastEpoch (a : ℕ) : (fastEpoch S a).FiniteRead := by
  unfold fastEpoch
  refine finiteRead_bind (finiteRead_charge _ _) fun _ => ?_
  split
  · exact finiteRead_pure _
  refine finiteRead_bind (fr_rawField S hc a) fun F0 => ?_
  refine finiteRead_bind ?_ fun r => ?_
  · refine finiteRead_andThen (fr_acceptField S hc a F0) fun F => ?_
    refine finiteRead_andThen (fr_buildProbes S hc a F _ _) fun probes => ?_
    refine finiteRead_andThen (fr_collectRows S hc a F _ _) fun rows => ?_
    split
    · exact finiteRead_pure _
    refine finiteRead_bind (fr_assemble S hc a F _ _) fun M => ?_
    refine finiteRead_bind (fr_wiedemann _ M) fun o => ?_
    split
    · exact finiteRead_pure _
    · refine finiteRead_andThen (fr_liftRoot S hc a F _ _) fun X => ?_
      exact finiteRead_bind (finiteRead_charge _ _) fun _ => finiteRead_pure _
  · split <;> exact finiteRead_pure _

end Stages

end Step2.Program
