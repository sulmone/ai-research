module

public import MainSettledProbeCountCm
public import AcceptedFieldArchiveCm
public import Batteries.Tactic.OpenPrivate
import all AcceptedFieldArchiveCm

public section

/-! The first accepted Main field, its original basis seed, and the
settled probe count enter one retained physical packet. -/
noncomputable section
namespace MainSettledFieldCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (frame state tape)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR)
open AcceptedFieldArchiveCm (accepted cells lapFee)
open NativeInitializedField (Proposal)
open NativeMixedLedger (FieldSlot)
open private add body from AcceptedFieldArchiveCm

set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 2800000

theorem project_strong {N n cap : ℕ}
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (bound : rows.length ≤ cap) :
    ∃ payload, Call AcceptedFieldArchiveCm.code (cells rows) (.pair (num (accepted outs).length) payload)
        (rows.length * lapFee cap + 5) ∧
      RL (Strong n) (accepted outs) payload := by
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
    have self : Within .self ρ AcceptedFieldArchiveCm.code 2 := Within.self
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
        related.2.1, data⟩
      have aSize : (accepted xs).length ≤ cap :=
        (List.length_filterMap_le _ _).trans ((later.length_eq.trans_le (by simpa using Nat.le_of_succ_le bound)))
      have width := Nat.size_le_size aSize
      unfold lapFee
      simp only [List.length_cons, Nat.succ_mul]
      omega


@[expose] def header (N n Q r : ℕ) (seed : T) :=
  CompactSourceArchivePlanCm.savedHeader N n Q r seed

@[expose] def input (extra header book rows : T) : T :=
  .pair extra (.pair header (.pair book rows))

@[expose] def packet (N n : ℕ) (extra seed first probes : T) : T :=
  .pair extra (.pair (num N) (.pair (num n) (.pair seed (.pair first probes))))

private def deliver : T :=
  let old := T.outer.fst
  let h := old.snd.fst.snd
  let p := T.app (.literal MainSettledProbeCountCm.program) old.snd.snd.fst
  let metadata := h.snd.snd.fst.mk (h.snd.snd.snd.fst.mk
    (h.snd.snd.snd.snd.fst.mk (T.arg.snd.fst.mk p.fst)))
  ((old.fst.mk metadata).mk (.literal (.bit true)))

private def acceptedBody : T :=
  .branch T.arg.fst (.literal (.pair .nil (.bit false))) deliver

private def scanBody : T :=
  .app (.lam acceptedBody) (.app (.literal AcceptedFieldArchiveCm.code) T.arg.snd.snd.snd)

def program : T := .pair scanBody .nil
def block := TreeIO.body program

@[expose] def fee (scanned cap count : ℕ) :=
  scanned * lapFee cap + MainSettledProbeCountCm.countFee count + 140

variable {N n m cap Q r : ℕ} {d : FieldSlot m → ℕ}
variable (P : ∀ i, Proposal N (d i)) (x : LateUniformProbeFamily.Tuple P)

theorem counted (extra seed : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    {leaf : Accepted n} {rest : List (Accepted n)}
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (size : rows.length ≤ cap)
    (nonempty : accepted outs = leaf :: rest) :
    ∃ first, Strong n leaf first ∧
      Call program (input extra (header N n Q r seed) (MainSettledProbeCountCm.raw P x) (cells rows))
        (.pair (packet N n extra seed first (MainSettledProbeCountCm.countPacket
          (MainSettledProbeCountCm.raw P x) (MainSettledProbeCountCm.count P))) (.bit true))
        (fee rows.length cap (MainSettledProbeCountCm.count P)) := by
  obtain ⟨payload, picked, records⟩ := project_strong rowMatch size
  rw [nonempty] at picked records
  obtain ⟨first, restData, rfl, real, restRecords⟩ := records
  refine ⟨first, real, ?_⟩
  apply Call.body
  let data := input extra (header N n Q r seed) (MainSettledProbeCountCm.raw P x) (cells rows)
  let ρ := frame scanBody data .nil
  have a : Within .arg ρ data 2 := .arg
  have projected := picked.run Within.literal a.right.right.right
  let reply := T.pair (num (rest.length+1)) (.pair first restData)
  let env := frame acceptedBody reply ρ
  have replyArg : Within .arg env reply 2 := .arg
  have retained : Within T.outer.fst env data 4 := Within.outer.left
  have head := retained.right.left.right
  have probes := (MainSettledProbeCountCm.counted P x).run Within.literal retained.right.right.left
  have exposed := head.right.right.left.mk (head.right.right.right.left.mk
    (head.right.right.right.right.left.mk (replyArg.right.left.mk probes.left)))
  have printed := (retained.left.mk exposed).mk (Within.literal (y:=T.bit true))
  have close := replyArg.left.positive (Nat.succ_pos _) printed (a:=T.literal (.pair .nil (.bit false)))
  exact (Within.app .lam projected close).mono (by unfold fee; omega)

end MainSettledFieldCm

#print axioms MainSettledFieldCm.counted
