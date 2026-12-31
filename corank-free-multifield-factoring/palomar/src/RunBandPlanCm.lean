/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RuntimeBandJobFramesCm
import all RuntimeBandJobFramesCm
import all CorrectedRuntimeBandQueueCm

public section

/-! Use a fixed path into the resident numerical plan, emit its job
frames, and mount the completed runtime band queue. -/
noncomputable section
namespace RunBandPlanCm

open BitTape BitXCode BitYCost
open TreeIO (tape width state)
open CorrectedRuntimeBandQueueCm (Job schedule)
open CorrectedPrivateSurveyCm (Public)

set_option maxHeartbeats 2800000
set_option maxRecDepth 30000

abbrev jobs := RuntimeBandJobFramesCm.jobs

/-- False selects the left child, true the right child. -/
@[expose] def follow : List Bool → T → T
  | [], t => t
  | b :: rest, t => follow rest (if b then t.right else t.left)

private def expression : List Bool → T → T
  | [], e => e
  | b :: rest, e => expression rest (if b then e.snd else e.fst)

def select (path : List Bool) : T := .pair (.mk (expression path .arg) (.literal (.bit false))) .nil

private theorem selection (path : List Bool) {e t ρ : T} {cost : ℕ} (h : Within e ρ t cost) :
    Within (expression path e) ρ (follow path t) (cost + path.length) := by
  induction path generalizing e t cost with
  | nil => exact h
  | cons b rest ih =>
    cases b
    · simpa only [expression, follow, Bool.false_eq_true, ite_false, List.length_cons,
        Nat.add_right_comm, Nat.add_assoc] using ih h.fst
    · simpa only [expression, follow, ite_true, List.length_cons, Nat.add_right_comm, Nat.add_assoc] using ih h.snd

@[expose] def selectFee (path : List Bool) := 2 + path.length + 1 + 1

theorem counted (path : List Bool) (decoded : T) :
    Call (select path) decoded (.pair (follow path decoded) (.bit false)) (selectFee path) :=
  Call.body ((selection path Within.arg).mk Within.literal)

abbrev Runtime := CorrectedRuntimeBandQueueCm.Port
abbrev Port := Runtime ⊕ (Pair.Port ⊕ Unit)

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (runtime : Store Runtime Cell) (pair : Store Pair.Port Cell) (plan : List Cell) : Store Port Cell :=
  Sum.elim runtime (Sum.elim pair (fun _ => plan))

@[expose] def planPort : Port := .inr (.inr ())
private def stage : Port := .inr (.inl .x)

private def copy := Block.copy planPort stage (by nofun)

private def armStage := Order.Control.one (fun (_ : View Port Cell) p =>
  match p with | .inr (.inl .second) => .push (.bit true) | _ => .stay)

private def pairLink : Link Pair.Port Port where
  toSlot p := some (.inr (.inl p))
  fromSlot | .inr (.inl p) => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | (_ | _)) i h <;> cases h; rfl

private def frameLink : Link RuntimeBandJobFramesCm.Port Port where
  toSlot | .source => some stage | .output => some (.inl (.inr .pending)) | _ => none
  fromSlot | .inr (.inl .x) => some .source | .inl (.inr .pending) => some .output | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((_ | e) | (i | _)) j h
    · cases h
    · cases e <;> cases h; rfl
    · cases i <;> cases h; rfl
    · cases h

private def runtimeLink : Link Runtime Port where
  toSlot p := some (.inl p)
  fromSlot | .inl p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def armJobs := Order.Control.one (fun (v : View Port Cell) p =>
  match p with
  | .inl (.inr .live) => if (v (.inl (.inr .pending))).isSome then .push .mark else .stay
  | _ => .stay)

private def projected (path : List Bool) := pairLink.subcall (TreeIO.body (select path))
private def frames := frameLink.subcall RuntimeBandJobFramesCm.block

def format (path : List Bool) := (((copy.seq armStage).seq (projected path)).seq frames).seq armJobs

def fee (path : List Bool) (decoded : T) (js : List Job) :=
  3 * width decoded + 4 + 1 + 1 + 1 +
    TreeIO.bill (select path) decoded (jobs js) false (selectFee path) + 1 +
    RuntimeBandJobFramesCm.fee js + 1 + 1

@[expose] def emptyPair : Store Pair.Port Cell := Pair.setup [] [] [] []

/-- The selected subtree supplies the concrete numerical windows for
this input. The runtime tape contains the exact two frames per item. -/
theorem ready (path : List Bool) (N : ℕ) (plan : T) (js : List Job)
    (selected : follow path (.pair (num N) plan) = jobs js)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (prior history provenance : List Cell) :
    let decoded := T.pair (num N) plan
    (format path).Exec
      (bank (CorrectedRuntimeBandQueueCm.input c s is [] prior history provenance) emptyPair (tape decoded))
      (bank (CorrectedRuntimeBandQueueCm.input c s is js prior history provenance) emptyPair (tape decoded))
      (fee path decoded js) := by
  intro decoded
  let start := CorrectedRuntimeBandQueueCm.input c s is [] prior history provenance
  let resident := tape decoded
  let unarmed := bank start (state decoded false) resident
  let armed := bank start (state decoded true) resident
  let trimmed := bank start (state (jobs js) false) resident
  let scheduleOnly := CorrectedRuntimeBandQueueCm.bank
    (CorrectedRuntimeBandQueueCm.core c s is prior [] [] [] [] []) (schedule js) [] history provenance
  let queued := bank scheduleOnly emptyPair resident
  have a : copy.Exec (bank start emptyPair resident) unarmed (3 * width decoded + 4) := by
    have kept := Block.copy_exec planPort stage (by nofun) (m := bank start emptyPair resident)
      (s := unarmed) (a := resident) rfl rfl rfl (by
        rintro (_ | (k | u)) inactive
        · rfl
        · cases k <;> first | rfl | exact (inactive rfl).elim
        · cases u; rfl)
    simpa only [copy, resident, TreeIO.tape_len] using kept
  have b : armStage.Exec unarmed armed 1 := by
    apply Order.Control.exec
    rintro (_ | (k | u))
    · rfl
    · cases k <;> rfl
    · cases u; rfl
  have computed := counted path decoded
  have eq : follow path decoded = jobs js := selected
  rw [eq] at computed
  have projected := pairLink.subrun (TreeIO.one computed) (m := armed) (s := trimmed)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (_ | (_ | u)) h
      · rfl
      · cases h
      · cases u; rfl)
  have made := frameLink.subrun (RuntimeBandJobFramesCm.run js) (m := trimmed) (s := queued)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((_ | e) | (k | u)) h
      · rfl
      · cases e <;> first | rfl | cases h
      · cases k <;> first | rfl | cases h
      · cases u; rfl)
  have last : armJobs.Exec queued
      (bank (CorrectedRuntimeBandQueueCm.input c s is js prior history provenance) emptyPair resident) 1 := by
    apply Order.Control.exec
    rintro ((_ | e) | (k | u))
    · rfl
    · cases e with
      | pending => rfl
      | history => rfl
      | provenance => rfl
      | live =>
        change (if (schedule js).head?.isSome then Cmd.push Cell.mark else Cmd.stay).act [] =
          if js.isEmpty then [] else [Cell.mark]
        cases js <;> simp [schedule, CorrectedRuntimeBandQueueCm.Job.frame, Packing.segment, Cmd.act]
    · cases k <;> rfl
    · cases u; rfl
  exact (((a.seq b).seq projected).seq made).seq last

theorem direct (N : ℕ) (js : List Job) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (prior history provenance : List Cell) :
    let decoded := T.pair (num N) (jobs js)
    (format [true]).Exec
      (bank (CorrectedRuntimeBandQueueCm.input c s is [] prior history provenance) emptyPair (tape decoded))
      (bank (CorrectedRuntimeBandQueueCm.input c s is js prior history provenance) emptyPair (tape decoded))
      (fee [true] decoded js) :=
  ready [true] N (jobs js) js rfl c s is prior history provenance

def block (path : List Bool) := (format path).draw.seq
  (runtimeLink.drawSub CorrectedRuntimeBandQueueCm.block)

theorem reached (path : List Bool) (N : ℕ) (plan : T) (js : List Job)
    (selected : follow path (.pair (num N) plan) = jobs js)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    {w : Stream} {old final earlier : List Public} {tags : List Cell} {coins : List Bool} {work : ℕ}
    (trace : CorrectedRuntimeBandQueueCm.Trace s is w js old final earlier tags coins work)
    (history provenance : List Cell) :
    let decoded := T.pair (num N) plan
    Draw.Covers w 0 coins ∧ (block path).Exec
      (bank (CorrectedRuntimeBandQueueCm.input c s is [] (CorrectedArchiveLedgerAppendCm.stream old).reverse
        history provenance) emptyPair (tape decoded))
      (bank (CorrectedRuntimeBandQueueCm.input c s is [] (CorrectedArchiveLedgerAppendCm.stream final).reverse
        ((CorrectedArchiveLedgerAppendCm.stream earlier).reverse ++ history) (tags.reverse ++ provenance))
        emptyPair (tape decoded)) coins (fee path decoded js + 1 + (work + 1)) := by
  intro decoded
  let initial := (CorrectedArchiveLedgerAppendCm.stream old).reverse
  let tail := (CorrectedArchiveLedgerAppendCm.stream final).reverse
  let merged := (CorrectedArchiveLedgerAppendCm.stream earlier).reverse ++ history
  let stamped := tags.reverse ++ provenance
  have mounted := ready path N plan js selected c s is initial history provenance
  obtain ⟨fair, ran⟩ := CorrectedRuntimeBandQueueCm.reached c s is trace history provenance
  have executed := runtimeLink.drawRun ran
    (m := bank (CorrectedRuntimeBandQueueCm.input c s is js initial history provenance) emptyPair (tape decoded))
    (s := bank (CorrectedRuntimeBandQueueCm.input c s is [] tail merged stamped) emptyPair (tape decoded))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | u)) h
      · cases h
      · rfl
      · cases u; rfl)
  exact ⟨fair, by simpa only [block, List.nil_append, initial, tail, merged, stamped, decoded] using
    mounted.draw.seq executed⟩

end RunBandPlanCm

#print axioms RunBandPlanCm.ready
#print axioms RunBandPlanCm.reached
