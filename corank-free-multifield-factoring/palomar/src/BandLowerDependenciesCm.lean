/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandCandidateArchiveCm
public import BandRequestFeedCm
public import BitTapePackBefore
public import BitYPreLogic
import all BitTapePackBefore
import all BitYPreLogic

public section

/-! Select every reported rational prime in the lower band. Survey
assigns the accepted archives consecutive request tags. Its measured
header drives the same emitter used by the band-request feed. -/
noncomputable section
namespace BandLowerDependenciesCm

open BitTape BitTape.Packing
open BitXCode BitYCost
open BitYPre (lt_apply le_apply and_apply)
open BitYPrivate (factorsTree listTree)
open TreeIO (tape width)
open FifthPrintedGateWiring (Report)

set_option maxHeartbeats 1600000

@[expose] noncomputable def within (lower upper p : ℕ) : Bool := decide (lower < p) && decide (p ≤ upper)

@[expose] noncomputable def primes (lower upper : ℕ) : SmallPart.Factors → List ℕ
  | [] => []
  | (p, _) :: fs => if within lower upper p then p :: primes lower upper fs else primes lower upper fs

theorem prime_mem (lower upper p : ℕ) (fs : SmallPart.Factors) :
    p ∈ primes lower upper fs ↔ lower < p ∧ p ≤ upper ∧ ∃ e, (p, e) ∈ fs := by
  induction fs with
  | nil => simp [primes]
  | cons item fs ih =>
    obtain ⟨q, e⟩ := item
    by_cases good : lower < q ∧ q ≤ upper
    · have yes : within lower upper q = true := by
        simpa only [within, Bool.and_eq_true, decide_eq_true_eq] using good
      simp only [primes, yes, ite_true, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (h | tail)
        · subst p
          exact ⟨good.1, good.2, e, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨l, u, d, h⟩ := ih.mp tail
          exact ⟨l, u, d, Or.inr h⟩
      · rintro ⟨l, u, d, h | tail⟩
        · exact Or.inl h.1
        · exact Or.inr (ih.mpr ⟨l, u, d, tail⟩)
    · have no : within lower upper q = false := Bool.eq_false_iff.mpr (by
        intro checked
        simp only [within, Bool.and_eq_true, decide_eq_true_eq] at checked
        exact good checked)
      simp only [primes, no, Bool.false_eq_true, ite_false, ih, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨l, u, d, tail⟩
        exact ⟨l, u, d, Or.inr tail⟩
      · rintro ⟨l, u, d, h | tail⟩
        · rw [h.1] at l u
          exact (good ⟨l, u⟩).elim
        · exact ⟨l, u, d, tail⟩

@[expose] def bounds (lower upper : ℕ) : T := .pair (num lower) (num upper)

private noncomputable def loop : T :=
  let p := T.arg.fst.fst
  let checks := T.app (.app YPrograms.code.Bool.and (.app (.app ltCode T.outer.fst) p))
    (.app (.app leCode p) T.outer.snd)
  let rest := T.app .self T.arg.snd
  .branch .arg (.literal .nil) (.branch checks rest (.mk p rest))

private def rowFee (lower upper : ℕ) := 38 * (lower.size + upper.size) + 170

private theorem loop_run (lower upper : ℕ) (fs : SmallPart.Factors) :
    Within loop (TreeIO.frame loop (factorsTree fs) (bounds lower upper))
      (listTree num (primes lower upper fs)) (fs.length * rowFee lower upper + 5) := by
  induction fs with
  | nil =>
    exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons pair fs ih =>
    obtain ⟨p, e⟩ := pair
    let env := TreeIO.frame loop (factorsTree ((p, e) :: fs)) (bounds lower upper)
    have a : Within .arg env (factorsTree ((p, e) :: fs)) 2 := Within.arg
    have key : Within T.arg.fst.fst env (num p) 4 := a.left.left
    have l : Within T.outer.fst env (num lower) 4 := Within.outer.left
    have u : Within T.outer.snd env (num upper) 4 := Within.outer.right
    have test := and_apply (lt_apply l key) (le_apply key u)
    have loopCall : Within (T.app .self T.arg.snd) env (listTree num (primes lower upper fs)) _ :=
      Within.app Within.self a.right ih
    have lmin := min_le_left lower.size p.size
    have hmin := min_le_right p.size upper.size
    have budget : 38 * min lower.size p.size + 38 * min p.size upper.size + 150 ≤
        rowFee lower upper := by unfold rowFee; omega
    change Within _ env (.bit (within lower upper p)) _ at test
    cases ok : within lower upper p <;> rw [ok] at test
    · simp only [primes, ok, Bool.false_eq_true, ite_false, List.length_cons, Nat.succ_mul]
      exact (a.yes (test.no loopCall)).mono (by omega)
    · simp only [primes, ok, ite_true, List.length_cons, Nat.succ_mul, listTree]
      exact (a.yes (test.yes (key.mk loopCall))).mono (by omega)

structure Archived where
  metadata : T
  rational : Report
  algebraic : Report

@[expose] noncomputable def Archived.tree (a : Archived) := BandCandidateArchiveCm.row a.metadata a.rational a.algebraic
@[expose] noncomputable def Archived.labels (lower upper : ℕ) (a : Archived) := primes lower upper a.rational.factors

noncomputable def project : T :=
  .pair (.app (.mk (.literal loop) T.arg.fst) T.arg.snd.snd.fst) .nil

def quote (lower upper : ℕ) (a : Archived) := a.rational.factors.length * rowFee lower upper + 20

theorem project_run (lower upper : ℕ) (a : Archived) :
    Call project (.pair (bounds lower upper) a.tree) (listTree num (a.labels lower upper))
      (quote lower upper a) := by
  apply Call.body
  have unpack : Within T.arg (TreeIO.frame project.left (.pair (bounds lower upper) a.tree) .nil)
      (.pair (bounds lower upper) a.tree) 2 := Within.arg
  exact (Within.app (Within.literal.mk unpack.left) unpack.right.right.left
    (loop_run lower upper a.rational.factors)).mono (by unfold quote; omega)

theorem reported_only (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (a : Archived) (lower upper p cutoff cofactor : ℕ)
    (verified : BitPrivatePointInput.acceptTest cutoff cofactor a.rational.factors = true)
    (emitted : p ∈ a.labels lower upper) :
    p.Prime ∧ lower < p ∧ p ≤ upper ∧ p ∣ cofactor := by
  obtain ⟨above, below, e, found⟩ := (prime_mem lower upper p _).mp emitted
  obtain ⟨_, factors, product⟩ := (BitPrivatePointInput.accept_test rh grh _ _ _).mp verified
  obtain ⟨pprime, _, ep⟩ := factors _ found
  have divisor : ∀ fs : SmallPart.Factors, (p, e) ∈ fs → p ∣ SmallPart.value fs := by
    intro fs
    induction fs with
    | nil => simp
    | cons pair fs ih =>
      obtain ⟨q, f⟩ := pair
      intro member
      rcases List.mem_cons.mp member with h | rest
      · cases h
        have pow : p ∣ p ^ e := dvd_pow_self p ep.ne'
        exact pow.trans (dvd_mul_right _ _)
      · exact (ih rest).trans (dvd_mul_left _ _)
  exact ⟨pprime, above, below, product ▸ divisor _ found⟩

@[expose] noncomputable def requests (lower upper : ℕ) (archives : List Archived) : List (List ℕ) :=
  archives.map (Archived.labels lower upper)

@[expose] noncomputable def info (lower upper : ℕ) (archives : List Archived) : Survey.Before.Info :=
  ⟨archives.length, Survey.largest (requests lower upper archives), bounds lower upper⟩

noncomputable def survey := Wire.walk (Survey.solver project).code

/-- The physical survey produces one consecutively tagged rational
request row for each archived witness in the supplied order. -/
theorem survey_exec (lower upper : ℕ) (archives : List Archived) (limit : ℕ)
    (contextFits : width (bounds lower upper) ≤ limit) (countFits : archives.length.size ≤ limit)
    (localFits : ∀ a ∈ archives, width a.tree ≤ limit ∧ Survey.wr (a.labels lower upper) ≤ limit ∧
      quote lower upper a ≤ limit) :
    survey.Exec
      (Once.bank (tape (Survey.state (bounds lower upper) 0 0)) (batch Archived.tree archives))
      (Once.bank (tape (info lower upper archives).h) (Survey.records (requests lower upper archives) 0))
      (Walk.price (Survey.solver project).code ((Survey.solver project).fee (Survey.cap limit))
        archives.length) := by
  have run := Survey.run (p := project) (i := 0) (d := 0) Archived.tree
    (Archived.labels lower upper) archives contextFits (by simpa only [Nat.zero_add] using countFits)
    (Nat.zero_le _) (fun a ha =>
      ⟨(localFits a ha).1, (localFits a ha).2.1, quote lower upper a, (localFits a ha).2.2,
        project_run lower upper a⟩)
  rw [Nat.zero_add, Nat.zero_max] at run
  exact Wire.walk_run run

abbrev Tape := BandRequestFeedCm.Tape ⊕ Unit

@[expose] def update (band : Store AnchorBandBody.Tape Cell) (incoming : List Cell) :
    Store AnchorBandBody.Tape Cell
  | .requests => incoming
  | port => band port

@[expose] def bank (band : Store AnchorBandBody.Tape Cell) (context header reqs : List Cell) : Store Tape Cell :=
  Sum.elim (BandRequestFeedCm.bank (update band reqs) header) (fun _ => context)

private def surveyLink : Link Once.Port Tape where
  toSlot | .x => some (.inr ()) | .out => some (.inl (.inl .requests))
  fromSlot | .inr _ => some .x | .inl (.inl .requests) => some .out | _ => none
  forward := by intro p i h; cases p <;> cases h <;> rfl
  backward := by
    rintro ((p | _) | _) i h
    · cases p <;> cases h; rfl
    · cases h
    · cases h; rfl

private def headerLink : Link Once.Port Tape where
  toSlot | .x => some (.inr ()) | .out => some (.inl (.inr ()))
  fromSlot | .inr _ => some .x | .inl (.inr _) => some .out | _ => none
  forward := by intro p i h; cases p <;> cases h <;> rfl
  backward := by
    rintro ((_ | _) | _) i h
    · cases h
    · cases h; rfl
    · cases h; rfl

private def emitLink : Link Once.Port Tape where
  toSlot | .x => some (.inl (.inr ())) | .out => some (.inl (.inl .requests))
  fromSlot | .inl (.inr _) => some .x | .inl (.inl .requests) => some .out | _ => none
  forward := by intro p i h; cases p <;> cases h <;> rfl
  backward := by
    rintro ((p | _) | _) i h
    · cases p <;> cases h; rfl
    · cases h; rfl
    · cases h

noncomputable def block :=
  ((surveyLink.subcall survey).seq (headerLink.subcall (Survey.Before.block false))).seq
    (emitLink.subcall (Wire.walk Emit.fast.code))

noncomputable def price (lower upper : ℕ) (archives : List Archived) (limit : ℕ) :=
  Walk.price (Survey.solver project).code ((Survey.solver project).fee (Survey.cap limit))
    archives.length + 1 + Survey.Before.cost false (info lower upper archives).size + 1 +
    Walk.price Emit.fast.code (Emit.fast.fee (Emit.cap (info lower upper archives).u)) archives.length

/-- Generate the next band's real request stream in the request port.
The other band ports retain their input contents. -/
theorem release (band : Store AnchorBandBody.Tape Cell) (lower upper : ℕ)
    (archives : List Archived) (limit : ℕ)
    (contextFits : width (bounds lower upper) ≤ limit) (countFits : archives.length.size ≤ limit)
    (localFits : ∀ a ∈ archives, width a.tree ≤ limit ∧ Survey.wr (a.labels lower upper) ≤ limit ∧
      quote lower upper a ≤ limit) :
    let next := requests lower upper archives
    let w := AnchorBandBody.codeWidth next
    block.Exec (bank band (tape (Survey.state (bounds lower upper) 0 0)) [] (batch Archived.tree archives))
      (bank band (tape (info lower upper archives).h) (tape (num w)) (Emit.stream w next 0))
      (price lower upper archives limit) := by
  intro next w
  let context := tape (info lower upper archives).h
  let tagged := Survey.records next 0
  let final := Emit.stream w next 0
  let start := bank band (tape (Survey.state (bounds lower upper) 0 0)) [] (batch Archived.tree archives)
  let surveyed := bank band context [] tagged
  let headed := bank band context (tape (num w)) tagged
  let released := bank band context (tape (num w)) final
  have a := surveyLink.subrun (survey_exec lower upper archives limit contextFits countFits localFits)
    (m := start) (s := surveyed) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((p | _) | _) h
      · cases p <;> first | rfl | cases h
      · rfl
      · cases h)
  have count : next.length = archives.length := List.length_map _
  have wg : (info lower upper archives).u = w := by
    change Emit.space archives.length (Survey.largest next) =
      Emit.space next.length (Survey.largest next)
    exact congrArg (fun n => Emit.space n (Survey.largest next)) count.symm
  have g : (Survey.Before.block false).Exec (Once.bank context [])
      (Once.bank context (tape (num w))) (Survey.Before.cost false (info lower upper archives).size) := by
    simpa only [context, Survey.Before.out, Bool.false_eq_true, ite_false, wg] using
      Survey.Before.exec false (info lower upper archives) le_rfl
  have b := headerLink.subrun g (m := surveyed) (s := headed)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro ((p | _) | _) h <;> first | rfl | cases h)
  have compiled : Walk.Rounds Emit.fast.code (Emit.fast.fee (Emit.cap w))
      tagged (num w) final (num w) archives.length := by
    have t : Walk.Rounds Emit.fast.code (Emit.fast.fee (Emit.cap w))
        tagged (num w) final (num w) next.length := Emit.compiled next
    exact count ▸ t
  have c := emitLink.subrun (Wire.walk_run compiled) (m := headed) (s := released)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((p | _) | _) h
      · cases p <;> first | rfl | cases h
      · cases h
      · rfl)
  have sameFee : (info lower upper archives).u = w := wg
  unfold block price
  rw [sameFee]
  exact (a.seq b).seq c

end BandLowerDependenciesCm

#print axioms BandLowerDependenciesCm.project_run
#print axioms BandLowerDependenciesCm.reported_only
#print axioms BandLowerDependenciesCm.release
