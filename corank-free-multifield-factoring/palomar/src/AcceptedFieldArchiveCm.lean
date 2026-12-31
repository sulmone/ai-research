module

public import FieldArchiveDecodeCm
public import SharedProbeTablesCm

public section

/-! Project only accepted coefficient rows out of the decoded field
archive. Preserve the coefficient closures and count the selected fields. -/
noncomputable section
namespace AcceptedFieldArchiveCm

open BitTape BitXCode BitYCost
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR)
open BitYSetup (PricedRow)

@[expose] def accepted {N n : ℕ} : List (Outcome N (Accepted n)) → List (Accepted n) :=
  List.filterMap (fun o => match o with | .row a => some a | _ => none)

private def add : T :=
  let item := T.outer.fst.fst.fst.snd.fst
  .mk (.app succCode T.arg.fst) (.mk item T.arg.snd)

private def body : T :=
  let tag := T.arg.fst.fst.fst
  let tail := T.app .self T.arg.snd
  .branch .arg (.literal (.pair (num 0) .nil))
    (.branch tag tail (.branch tag.snd (.app (.lam add) tail) tail))

def code : T := .pair body .nil
@[expose] def cells (rows : List T) := FieldArchiveDecodeCm.listTree (rows.map fun y => .pair y .nil)
@[expose] def lapFee (cap : ℕ) := 15 * cap.size + 75

theorem project_call {N n cap : ℕ}
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (bound : rows.length ≤ cap) :
    ∃ payload, Call code (cells rows) (.pair (num (accepted outs).length) payload)
        (rows.length * lapFee cap + 5) ∧
      RL (PricedRow n (BitYProbeCount.access (n + 3) + 20)) (accepted outs) payload := by
  induction valid with
  | nil =>
    refine ⟨.nil, Call.body ((Within.arg.no Within.literal).mono (by simp)), rfl⟩
  | @cons x y xs ys related later ih =>
    obtain ⟨payload, rest, data⟩ := ih (by simpa using Nat.le_of_succ_le bound)
    obtain ⟨p, closure, equal, run⟩ := rest
    cases equal
    let ρ := TreeIO.frame body (cells (y :: ys)) .nil
    have arg : Within .arg ρ (cells (y :: ys)) 2 := Within.arg
    have tag : Within T.arg.fst.fst.fst ρ y.left 5 := arg.left.left.fst
    have self : Within .self ρ code 2 := Within.self
    have recursed := Within.app self arg.right run
    cases x with
    | failed =>
      have label : y.left = .nil := related.1
      rw [label] at tag
      refine ⟨payload, Call.body ((arg.yes (tag.no recursed)).mono ?_), data⟩
      unfold lapFee
      simp only [List.length_cons, Nat.succ_mul]
      omega
    | factor d proper =>
      have label : y.left = .tag 2 := related.1
      rw [label] at tag
      refine ⟨payload, Call.body ((arg.yes (tag.yes (tag.right.yes recursed))).mono ?_), data⟩
      unfold lapFee
      simp only [List.length_cons, Nat.succ_mul]
      omega
    | row a =>
      have label : y.left = .tag 1 := related.1
      rw [label] at tag
      let ctx := TreeIO.frame add (.pair (num (accepted xs).length) payload) ρ
      have old : Within .outer ctx ρ 3 := Within.outer
      have row : Within T.outer.fst.fst.fst.snd.fst ctx y.right.left 8 :=
        old.left.left.left.snd.fst
      have count : Within T.arg.fst ctx (num (accepted xs).length) 3 := Within.arg.left
      have output := (BitYPre.succ_apply count).mk (row.mk Within.arg.right)
      have whole : Within body ρ (.pair (num (accepted (.row a :: xs)).length) (.pair y.right.left payload)) _ :=
        arg.yes (tag.yes (tag.right.no (Within.app Within.lam recursed output)))
      refine ⟨.pair y.right.left payload, Call.body (whole.mono ?_), y.right.left, payload, rfl,
        related.2.1.2, data⟩
      have aSize : (accepted xs).length ≤ cap :=
        (List.length_filterMap_le _ _).trans ((later.length_eq.trans_le (by simpa using Nat.le_of_succ_le bound)))
      have width := Nat.size_le_size aSize
      unfold lapFee
      simp only [List.length_cons, Nat.succ_mul]
      omega


@[expose] def mountInput (N n A : ℕ) (raw : T) :=
  T.pair (num N) (.pair (num n) (.pair (num A) raw))

private def finish : T :=
  let old := T.outer.fst
  let count := T.app predCode T.arg.fst
  let packet := T.mk old.fst (.mk old.snd.fst (.mk count (.mk old.snd.snd.fst T.arg.snd)))
  .branch T.arg.fst (.literal (.pair .nil (.bit false))) (.mk packet (.literal (.bit true)))

private def mountBody : T :=
  .app (.lam finish) (.app (.literal code) T.arg.snd.snd.snd)

def mountProgram : T := .pair mountBody .nil

@[expose] def price (size cap : ℕ) := size * lapFee cap + 15 * cap.size + 120

@[expose] def ready (N n A count : ℕ) (payload : T) : T × Bool :=
  match count with
  | 0 => (.nil, false)
  | m + 1 => (SharedProbeTablesCm.input N n m A payload, true)

theorem mount_call {N n cap : ℕ} (A : ℕ)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (bound : rows.length ≤ cap) :
    ∃ payload, let result := ready N n A (accepted outs).length payload
      Call mountProgram (mountInput N n A (cells rows)) (.pair result.1 (.bit result.2))
        (price rows.length cap) ∧
      RL (PricedRow n (BitYProbeCount.access (n + 3) + 20)) (accepted outs) payload := by
  obtain ⟨payload, project, data⟩ := project_call valid bound
  refine ⟨payload, ?_, data⟩
  apply Call.body
  let ρ := TreeIO.frame mountBody (mountInput N n A (cells rows)) .nil
  have old : Within .arg ρ (mountInput N n A (cells rows)) 2 := Within.arg
  have read := project.run Within.literal old.right.right.right
  cases size : (accepted outs).length with
  | zero =>
    rw [size] at read
    have finishRun : Within finish (TreeIO.frame finish (.pair (num 0) payload) ρ)
        (.pair .nil (.bit false)) 6 :=
      (Within.arg.left.no Within.literal).mono (by decide)
    exact (Within.app Within.lam read finishRun).mono (by unfold price; omega)
  | succ m =>
    rw [size] at read
    let ctx := TreeIO.frame finish (.pair (num (m + 1)) payload) ρ
    have a : Within .arg ctx (.pair (num (m + 1)) payload) 2 := Within.arg
    have old : Within T.outer.fst ctx (mountInput N n A (cells rows)) 4 := Within.outer.left
    have dec := BitYPre.pred_visit a.left
    rw [Nat.add_sub_cancel] at dec
    have packet := old.left.mk (old.right.left.mk (dec.mk (old.right.right.left.mk a.right)))
    have finishRun : Within finish ctx
        (.pair (SharedProbeTablesCm.input N n m A payload) (.bit true)) _ :=
      Within.positive a.left (Nat.succ_pos _) (packet.mk Within.literal)
    have sizeBound : (accepted outs).length ≤ cap :=
      (List.length_filterMap_le _ _).trans (valid.length_eq.trans_le bound)
    have bits := Nat.size_le_size (size.symm ▸ sizeBound)
    exact (Within.app Within.lam read finishRun).mono (by unfold price; omega)

def mount := TreeIO.body mountProgram

theorem mount_exec {N n cap : ℕ} (A : ℕ)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (bound : rows.length ≤ cap) :
    ∃ payload, let result := ready N n A (accepted outs).length payload
      mount.Exec (TreeIO.state (mountInput N n A (cells rows)) true) (TreeIO.state result.1 result.2)
        (TreeIO.bill mountProgram (mountInput N n A (cells rows)) result.1 result.2
          (price rows.length cap)) ∧
      RL (PricedRow n (BitYProbeCount.access (n + 3) + 20)) (accepted outs) payload := by
  obtain ⟨payload, call, proved⟩ := mount_call A valid bound
  exact ⟨payload, TreeIO.one call, proved⟩

end AcceptedFieldArchiveCm

#print axioms AcceptedFieldArchiveCm.project_call
#print axioms AcceptedFieldArchiveCm.mount_exec
