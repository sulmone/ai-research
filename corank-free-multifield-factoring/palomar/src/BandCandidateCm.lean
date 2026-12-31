/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandPointCm
public import BitTapeTrialDecode
import all BitTapeTrialDecode

public section

/-! Decode one reached Brown strip rank, check the primitive point,
and emit the two exact jobs consumed by the Wave 3F screen. -/
noncomputable section
namespace BandCandidateCm

open BitTape BitXCode BitYCost
open BitYFeasible (Fast Num Small)
open BitYPublic.Floor.Rank (decoded encode rep)
open BitYSource.Rank (Job Request)
open BitPrivatePointInput (rawTest)
open BitPrivateInternalInput (norm)
open TreeIO (state width)

set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {N : ℕ}

@[expose] noncomputable def rational (Q r : ℕ) (v : ℕ × ℕ) : ℕ := r * v.2 - Q * v.1

@[expose] noncomputable def splitJobs (bulk : Bool) (R : Request N) (v : ℕ × ℕ) : T :=
  let rat : BandParentCm.Job :=
    ⟨⟨false, N, R.params.base, R.params.y, rational R.s.Q R.s.r v⟩,
      if bulk then 1 else R.s.q⟩
  let alg : BandScreenCm.Request :=
    ⟨R.params.fast, N, R.params.base, R.params.Y, norm R.F v⟩
  .pair rat.input (if bulk then
    (ModularAnchorCm.Anchor.mk ⟨alg, R.s.q⟩ v.1 v.2 R.s.slope).input else alg.input)

@[expose] noncomputable def value (bulk : Bool) (R : Request N) (i : ℕ) : T :=
  if Trial.got R i then splitJobs bulk R (R.job i).v else .nil

@[expose] noncomputable def pointData (j : Job) : T :=
  .pair (rep (decoded j.p)).left
    (.pair (encode j.v) (.pair (num (rational j.p.Q j.p.r j.v)) (num (norm j.F j.v))))

private theorem rational_fast : Num Job.args Job.bound (fun j => rational j.p.Q j.p.r j.v) := by
  have q : Num Job.args Job.bound (fun j => j.p.Q) :=
    ⟨BitYPublic.Transaction.along BitYPublic.Floor.Rank.arg_Q.width Job.p Job.p_small,
      Job.init.left.right.right.right.left⟩
  have r : Num Job.args Job.bound (fun j => j.p.r) :=
    ⟨BitYPublic.Transaction.along BitYPublic.Floor.Rank.arg_r.width Job.p Job.p_small,
      Job.init.left.right.right.right.right.left⟩
  exact (r.mul Job.coords.2).sub (q.mul Job.coords.1)

private theorem point_fast : Fast Job.args Job.bound pointData :=
  (BitYProbeCount.fstFast Job.decoded_fast).pair
    ((Job.coords.1.fast.pair Job.coords.2.fast).pair (rational_fast.fast.pair Job.magnitude.fast))

private theorem uniform : ∃ code : T, ∃ exp : ℕ, ∀ j env,
    Within code (.pair j.args env) (pointData j) ((j.bound + 2) ^ exp) := by
  obtain ⟨code, _, ⟨exp, fee⟩, run⟩ := point_fast
  exact ⟨code, exp, fun j env => (run j env).mono (fee j)⟩

private noncomputable def core := Classical.choose uniform
private noncomputable def exponent := Classical.choose (Classical.choose_spec uniform)

private theorem core_run (j : Job) (env : T) :
    Within core (.pair j.args env) (pointData j) ((j.bound + 2) ^ exponent) :=
  Classical.choose_spec (Classical.choose_spec uniform) j env

private noncomputable def pack (bulk : Bool) : T :=
  let req := T.outer.fst.snd.snd
  let strip := req.fst
  let conf := req.snd.snd
  let point := T.arg.snd.fst
  let p := strip.fst
  let rat := T.mk (.literal (.bit false))
    (.mk conf.fst (.mk conf.snd.snd.snd.snd.fst
      (.mk conf.snd.snd.fst T.arg.snd.snd.fst)))
  let alg := T.mk conf.snd.snd.snd.snd.snd.snd.fst
    (.mk conf.fst (.mk conf.snd.snd.snd.snd.fst
      (.mk conf.snd.snd.snd.fst T.arg.snd.snd.snd)))
  let test := T.app YPrograms.code.BitPrivatePointInput.rawTest point
  let stop := T.literal (.pair .nil (.bit false))
  let x := T.mk (if bulk then .literal (num 1) else p) rat
  let y := if bulk then
    T.mk p (.mk point.fst (.mk point.snd (.mk strip.snd.snd.snd.snd.snd (.mk p alg))))
    else alg
  .branch T.arg.fst stop (.branch test stop (.mk (.mk x y) (.literal (.bit true))))

private noncomputable def compute (entry : T) (bulk : Bool) : T :=
  .app (.lam (pack bulk)) (.app (.lam core) (Trial.collect entry))

private noncomputable def producer (entry : T) (bulk : Bool) : T := .pair (compute entry bulk) .nil

private theorem pack_run (bulk : Bool) (ctx : T) (R : Request N) (i : ℕ) (env : T) :
    Within (pack bulk)
      (TreeIO.frame (pack bulk) (pointData (R.job i)) (.pair (Trial.drawn ctx R i) env))
      (.pair (value bulk R i) (.bit (Trial.got R i)))
      (BitYPublic.Transaction.rawCharge (R.job i).v + 250) := by
  let frame := TreeIO.frame (pack bulk) (pointData (R.job i)) (.pair (Trial.drawn ctx R i) env)
  have d : Within .arg frame (pointData (R.job i)) 2 := Within.arg
  have orig : Within T.outer.fst frame (Trial.drawn ctx R i) 4 := Within.outer.left
  have req := orig.right.right
  have strip := req.left
  have conf := req.right.right
  have test := BitYPublic.Transaction.raw d.right.left
  have tag := d.left
  change Within _ _ (rep (decoded (R.job i).p)).left _ at tag
  have rat := (Within.literal (y := T.bit false)).mk (conf.left.mk (conf.right.right.right.right.left.mk
    (conf.right.right.left.mk d.right.right.left)))
  have alg := conf.right.right.right.right.right.right.left.mk
    (conf.left.mk (conf.right.right.right.right.left.mk
      (conf.right.right.right.left.mk d.right.right.right)))
  unfold value Trial.got
  cases h : (decoded (R.job i).p).1 with
  | none =>
    simp only [h, rep] at tag
    exact (tag.no Within.literal).mono (by omega)
  | some v =>
    simp only [h, rep] at tag
    cases gate : rawTest (R.job i).v <;> rw [gate] at test
    · exact (tag.yes (test.no Within.literal)).mono (by omega)
    · cases bulk
      · exact (tag.yes (test.yes (((strip.left.mk rat).mk alg).mk Within.literal))).mono (by omega)
      · have point := d.right.left
        have p := strip.left
        have slope := strip.right.right.right.right.right
        have input := p.mk (point.left.mk (point.right.mk (slope.mk (p.mk alg))))
        exact (tag.yes (test.yes (((Within.literal.mk rat).mk input).mk Within.literal))).mono
          (by omega)

noncomputable def visits (R : Request N) (i limit : ℕ) :=
  limit + (Request.maxJob limit + 2) ^ exponent +
    BitYPublic.Transaction.rawCharge (R.job i).v + 380

private theorem produce_run {entry ctx : T} {R : Request N} {limit i : ℕ}
    (bulk : Bool) (ready : Trial.Ok entry ctx R limit) (size : i.size ≤ BitYSource.Rank.width R.s) :
    Call (producer entry bulk) (Trial.drawn ctx R i)
      (.pair (value bulk R i) (.bit (Trial.got R i))) (visits R i limit) := by
  apply Call.body
  have room := Nat.pow_le_pow_left (Nat.add_le_add_right (R.job_bound ready.2.2.1 i size) 2) exponent
  exact (Within.app Within.lam
    (Within.app Within.lam (Trial.collect_run ready i _) (core_run (R.job i) _))
    (pack_run bulk ctx R i _)).mono (by unfold visits; omega)

noncomputable def generator (entry : T) (bulk : Bool) : Draw.Block Pair.Port :=
  Trial.Sample.block.seq (TreeIO.body (producer entry bulk)).draw

noncomputable def fee (entry ctx : T) (bulk : Bool) (R : Request N) (i limit : ℕ) : ℕ :=
  Trial.Sample.charge limit (width (Trial.request ctx R)) + 1 +
    TreeIO.bill (producer entry bulk) (Trial.drawn ctx R i) (value bulk R i)
      (Trial.got R i) (visits R i limit)

/-- Only one fixed-width rank prefix is read. Padding and nonprimitive
points produce a closed job flag. No factor report is needed here. -/
theorem draw {entry ctx : T} {R : Request N} {limit i : ℕ} {bits tail : List Bool}
    (bulk : Bool) (ready : Trial.Ok entry ctx R limit)
    (hit : BitPrivateRankInput.rankInput R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope bits =
      some (i, tail)) :
    ∃ used, bits = used ++ tail ∧
      (generator entry bulk).Exec (state (Trial.request ctx R) true)
        (state (value bulk R i) (Trial.got R i)) used (fee entry ctx bulk R i limit) := by
  obtain ⟨used, split, read⟩ := Trial.Sample.run ready.2.2.1 ready.2.1 hit
  have size := BitYSource.Rank.drawn (s := R.s) hit
  have build := TreeIO.one (produce_run bulk ready size)
  exact ⟨used, split, by simpa only [generator, fee, List.append_nil] using read.seq build.draw⟩

theorem homogeneous_value (R : Request N) (v : ℕ × ℕ) (positive : R.s.Q * v.1 ≤ R.s.r * v.2) :
    rational R.s.Q R.s.r v = ((v.1 : ℤ) * R.s.Q - (v.2 : ℤ) * R.s.r).natAbs := by
  rw [show (v.1 : ℤ) * R.s.Q - (v.2 : ℤ) * R.s.r =
    -(((R.s.r * v.2 - R.s.Q * v.1 : ℕ) : ℤ)) by
      rw [Int.natCast_sub positive]
      push_cast
      ring]
  simp [rational]

@[expose] noncomputable def screen (bulk : Bool) : Draw.Block Pair.Port :=
  if bulk then BandPointCm.anchor else BandPointCm.source

noncomputable def screened (entry : T) (bulk : Bool) : Draw.Block Pair.Port :=
  (generator entry bulk).seq ((screen bulk).again .second)

theorem rejected {entry ctx : T} {R : Request N} {limit i : ℕ} {bits tail : List Bool}
    (bulk : Bool) (ready : Trial.Ok entry ctx R limit) (miss : Trial.got R i = false)
    (hit : BitPrivateRankInput.rankInput R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope bits =
      some (i, tail)) :
    ∃ used, bits = used ++ tail ∧
      (screened entry bulk).Exec (state (Trial.request ctx R) true) (state .nil false)
        used (fee entry ctx bulk R i limit + 1 + 1) := by
  obtain ⟨used, split, sampled⟩ := draw bulk ready hit
  simp only [miss, value, Bool.false_eq_true, ite_false] at sampled
  have stopped := sampled.seq (Suspend.bypass (P := screen bulk) (y := .nil))
  exact ⟨used, split, by simpa only [screened, List.append_nil] using stopped⟩

/-- Reached factor screens consume only their own subsequent bits. -/
theorem forwarded {entry ctx out : T} {R : Request N} {limit i work : ℕ}
    {bits rest : List Bool} {screenCoins : List Bool}
    (bulk : Bool) (ready : Trial.Ok entry ctx R limit) (good : Trial.got R i = true)
    (hit : BitPrivateRankInput.rankInput R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope bits =
      some (i, screenCoins ++ rest))
    (ran : (screen bulk).Exec (state (splitJobs bulk R (R.job i).v) true)
      (state out false) screenCoins work) :
    ∃ used, bits = (used ++ screenCoins) ++ rest ∧
      (screened entry bulk).Exec (state (Trial.request ctx R) true) (state out false)
        (used ++ screenCoins) (fee entry ctx bulk R i limit + 1 + (work + 2 + 1)) := by
  obtain ⟨used, split, sampled⟩ := draw bulk ready hit
  simp only [good, value, ite_true] at sampled
  exact ⟨used, by rw [split, List.append_assoc], sampled.seq (Suspend.once ran)⟩

theorem occupied (R : Request N) (i : ℕ) (s : ZMod R.s.q)
    (representative : s.val = R.s.slope) (qpos : 0 < R.s.q)
    (fieldPrime : R.s.Q ∈ FifthIncoming.fieldPrimes R.s.M)
    (offset : R.s.r ∈ FifthIncoming.offsets R.s.M)
    (fits : PhysicalStripFibres.low R.s.M R.s.V ≤ PhysicalStripFibres.high R.s.M R.s.V)
    (good : Trial.got R i = true) :
    (R.job i).v ∈ FifthChildRationalPopulation.rawBox R.s.q R.s.M R.s.V R.s.Q R.s.r s := by
  have de : (decoded (R.job i).p).1 = PhysicalStripRank.decode R.s.q R.s.M R.s.V R.s.Q R.s.r
      s.val i := by rw [representative]; exact R.decode_eq i
  unfold Trial.got at good
  cases found : (decoded (R.job i).p).1 with
  | none => simp [found] at good
  | some v =>
    have chose : (R.job i).v = v := by
      unfold Job.v BitYPublic.Floor.Rank.chosen
      rw [found]
      rfl
    have accepted := de.symm.trans found
    rw [PhysicalStripRank.decode, PhysicalStripRank.fullCount s qpos fieldPrime offset fits] at accepted
    split at accepted
    · rename_i available
      cases accepted
      rw [chose]
      exact PhysicalStripRank.pointMem s qpos fieldPrime offset fits available
    · cases accepted

theorem occupied_norms (R : Request N) (i : ℕ) (s : ZMod R.s.q)
    (inside : (R.job i).v ∈ FifthChildRationalPopulation.rawBox R.s.q R.s.M R.s.V R.s.Q R.s.r s) :
    let v := (R.job i).v
    rational R.s.Q R.s.r v = ((v.1 : ℤ) * R.s.Q - (v.2 : ℤ) * R.s.r).natAbs ∧
      norm R.F v = FieldIncidences.norm R.F v ∧
      R.s.M * R.s.V ≤ 16 * rational R.s.Q R.s.r v ∧
      8 * rational R.s.Q R.s.r v ≤ R.s.M * R.s.V := by
  have tests := (Finset.mem_filter.mp inside).2
  exact ⟨homogeneous_value R (R.job i).v tests.1.le, BitPrivateInternalInput.norm_eq _ _,
    tests.2.1, tests.2.2.1⟩

theorem primitive (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (R : Request N) (i : ℕ) (good : Trial.got R i = true) :
    (R.job i).v.2.Prime ∧ (R.job i).v.1.Coprime (R.job i).v.2 := by
  unfold Trial.got at good
  simp only [Bool.and_eq_true] at good
  have passed := good.2
  exact (BitPrivatePointInput.raw_test rh grh _).mp passed

theorem rank_length {R : Request N} {i : ℕ} {bits tail : List Bool}
    (hit : BitPrivateRankInput.rankInput R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope bits =
      some (i, tail)) :
    tail.length + BitYSource.Rank.width R.s = bits.length := by
  rw [← Trial.Sample.reads R.s] at hit
  simp only [Trial.Sample.reader, SmallFactorFairBlocks.digit, FairCursorLaw.mapped,
    FairStoppedSuffix.Reader.execute_bind, FairKalaiIndex.word_read] at hit
  cases read : KalaiExactCoin.readWord (BitYSource.Rank.width R.s) bits with
  | none => simp [read] at hit
  | some pair =>
    obtain ⟨word, rest⟩ := pair
    rw [read] at hit
    cases hit
    exact KalaiExactCoin.read_word_length read

@[expose] noncomputable def jobWidth (N limit : ℕ) :=
  100 * (N.size + limit + Request.pointCap true limit + Request.pointCap false limit + 1)

theorem value_width {R : Request N} {limit i : ℕ}
    (bulk : Bool) (ready : R.sized limit) (rank : i.size ≤ BitYSource.Rank.width R.s) :
    width (value bulk R i) ≤ jobWidth N limit := by
  cases gate : Trial.got R i with
  | false => simp only [value, gate, Bool.false_eq_true, ite_false, TreeIO.nil_width, jobWidth]; omega
  | true =>
    let v := (R.job i).v
    have rat := (R.point_width true ready i rank)
    have alg := (R.point_width false ready i rank)
    have hrat : (rational R.s.Q R.s.r v).size ≤ Request.pointCap true limit := rat.a
    have halg : (norm R.F v).size ≤ Request.pointCap false limit := alg.b
    have hpoint : v.1.size + v.2.size ≤ Request.pointCap true limit := rat.point
    obtain ⟨baseFits, lowFits, highFits⟩ := ready.2
    have sz := ready.1
    unfold BitYPublic.Floor.Strip.size at sz
    have room (b : Bool) : width (.bit b) ≤ 3 := by cases b <;> decide
    have h0 := room false
    have h1 := room R.params.fast
    have pq := Genus.width_num R.s.q
    have sr := Genus.width_num R.s.slope
    have p1 := Genus.width_num v.1
    have p2 := Genus.width_num v.2
    have total := Genus.width_num N
    have base := Genus.width_num R.params.base
    have y := Genus.width_num R.params.y
    have Y := Genus.width_num R.params.Y
    have ratSize := Genus.width_num (rational R.s.Q R.s.r v)
    have algSize := Genus.width_num (norm R.F v)
    have unity : width (num 1) ≤ 5 := by decide
    dsimp only [v] at hrat halg hpoint p1 p2 ratSize algSize
    cases bulk <;>
      simp only [value, gate, ite_true, splitJobs, BandParentCm.Job.input,
        BandScreenCm.Request.input, ModularAnchorCm.Anchor.input, ScreenReport.input,
        Bool.false_eq_true, ite_false, TreeIO.pair_width, jobWidth] <;>
      change _ ≤ 100 * (N.size + limit + Request.pointCap true limit + Request.pointCap false limit + 1) <;>
      omega

private noncomputable def visitsCeiling (limit : ℕ) :=
  limit + (Request.maxJob limit + 2) ^ exponent +
    BitYSource.Point.guardCost (Request.pointCap false limit) + 380

noncomputable def feeCeiling (entry ctx : T) (bulk : Bool) (R : Request N) (limit : ℕ) : ℕ :=
  Trial.Sample.charge limit (width (Trial.request ctx R)) + 1 +
    TreeIO.cubic (producer entry bulk)
      (40 * (Trial.Sample.cap limit + jobWidth N limit) + visitsCeiling limit + 40)

/-- A uniform charge covers padding, rejected and accepted raw points
at any reached rank. The bound depends on the mounted request widths. -/
theorem fee_le {entry ctx : T} {R : Request N} {limit i : ℕ}
    (bulk : Bool) (ready : Trial.Ok entry ctx R limit) (rank : i.size ≤ BitYSource.Rank.width R.s) :
    fee entry ctx bulk R i limit ≤ feeCeiling entry ctx bulk R limit := by
  have h := rank.trans (Trial.Sample.width_le ready.2.2.1)
  have encoded := Genus.width_num i
  have prepared := ready.2.1
  have a : width (Trial.drawn ctx R i) ≤ Trial.Sample.cap limit := by
    rw [Trial.drawn, TreeIO.pair_width]
    unfold Trial.Sample.cap
    omega
  have b := value_width bulk ready.2.2.1 rank
  have guard : BitYPublic.Transaction.rawCharge (R.job i).v ≤
      BitYSource.Point.guardCost (Request.pointCap false limit) :=
    BitYSource.Point.guard_le (R.point_width false ready.2.2.1 i rank).point
  unfold fee feeCeiling
  apply Nat.add_le_add_left
  apply TreeIO.cubic_bound
  unfold TreeIO.visits visits visitsCeiling
  omega

@[expose] noncomputable def metadata (bulk : Bool) (field : ℕ) (R : Request N) (i : ℕ) : T :=
  .pair (num field) (.pair (encode (R.job i).v)
    (.pair (.bit bulk) (.pair (num R.s.q) (num R.s.slope))))

@[expose] noncomputable def retainedValue (bulk : Bool) (field : ℕ) (R : Request N) (i : ℕ) : T :=
  if Trial.got R i then .pair (splitJobs bulk R (R.job i).v) (metadata bulk field R i) else .nil

private noncomputable def retainBody (bulk : Bool) : T :=
  let original := T.outer.snd.snd.fst
  let point := T.outer.fst.snd.fst
  let field := original.snd.fst.fst
  let strip := original.snd.snd.fst
  let tag := T.mk field (.mk point (.mk (.literal (.bit bulk))
    (.mk strip.fst strip.snd.snd.snd.snd.snd)))
  .branch T.arg.snd (.literal (.pair .nil (.bit false)))
    (.mk (.mk T.arg.fst tag) (.literal (.bit true)))

private noncomputable def retainPack (bulk : Bool) : T :=
  .app (.lam (retainBody bulk)) (.app (.mk (.literal (pack bulk)) .outer) .arg)

private theorem retain_body_run (bulk : Bool) (field : ℕ) (ctx : T) (R : Request N) (i : ℕ) (env : T) :
    Within (retainBody bulk)
      (TreeIO.frame (retainBody bulk) (.pair (value bulk R i) (.bit (Trial.got R i)))
        (TreeIO.frame (retainPack bulk) (pointData (R.job i))
          (.pair (Trial.drawn (.pair (num field) ctx) R i) env)))
      (.pair (retainedValue bulk field R i) (.bit (Trial.got R i))) 100 := by
  let place := TreeIO.frame (retainBody bulk) (.pair (value bulk R i) (.bit (Trial.got R i)))
    (TreeIO.frame (retainPack bulk) (pointData (R.job i))
        (.pair (Trial.drawn (.pair (num field) ctx) R i) env))
  have trial : Within T.outer.snd.snd.fst place (Trial.drawn (.pair (num field) ctx) R i) 6 :=
    Within.outer.right.right.left
  have arg : Within T.arg place (.pair (value bulk R i) (.bit (Trial.got R i))) 2 :=
    Within.arg
  have point : Within T.outer.fst.snd.fst place (encode (R.job i).v) 6 := Within.outer.left.right.left
  have strip := trial.right.right.left
  have tag := trial.right.left.left.mk
    (point.mk ((Within.literal (y := T.bit bulk)).mk
      (strip.left.mk strip.right.right.right.right.right)))
  change Within (retainBody bulk) place
    (.pair (retainedValue bulk field R i) (.bit (Trial.got R i))) 100
  cases good : Trial.got R i
  · simp only [retainedValue, good, Bool.false_eq_true, ite_false]
    have flag := arg.right
    rw [good] at flag
    exact (flag.no Within.literal).mono (j := 100) (by decide)
  · simp only [retainedValue, good, ite_true]
    have flag := arg.right
    have jobs := arg.left
    rw [good] at flag
    simp only [value, good, ite_true] at jobs
    exact (flag.yes ((jobs.mk tag).mk Within.literal)).mono (j := 100) (by decide)

private theorem retain_pack_run (bulk : Bool) (field : ℕ) (ctx : T) (R : Request N) (i : ℕ) (env : T) :
    Within (retainPack bulk) (TreeIO.frame (retainPack bulk) (pointData (R.job i))
          (.pair (Trial.drawn (.pair (num field) ctx) R i) env))
      (.pair (retainedValue bulk field R i) (.bit (Trial.got R i)))
      (BitYPublic.Transaction.rawCharge (R.job i).v + 360) :=
  (Within.app Within.lam
    (Within.app (Within.literal.mk Within.outer) Within.arg
      (pack_run bulk (.pair (num field) ctx) R i env))
    (retain_body_run bulk field ctx R i env)).mono (by omega)

private noncomputable def archiveProducer (entry : T) (bulk : Bool) : T :=
  .pair (.app (.lam (retainPack bulk)) (.app (.lam core) (Trial.collect entry))) .nil

private theorem archive_produce_run {entry ctx : T} {R : Request N} {limit i field : ℕ}
    (bulk : Bool) (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (size : i.size ≤ BitYSource.Rank.width R.s) :
    Call (archiveProducer entry bulk) (Trial.drawn (.pair (num field) ctx) R i)
      (.pair (retainedValue bulk field R i) (.bit (Trial.got R i))) (visits R i limit + 110) := by
  apply Call.body
  have room := Nat.pow_le_pow_left (Nat.add_le_add_right (R.job_bound ready.2.2.1 i size) 2) exponent
  exact (Within.app Within.lam
    (Within.app Within.lam (Trial.collect_run ready i _) (core_run (R.job i) _))
    (retain_pack_run bulk field ctx R i _)).mono (by unfold visits; omega)

noncomputable def archiveGenerator (entry : T) (bulk : Bool) : Draw.Block Pair.Port :=
  Trial.Sample.block.seq (TreeIO.body (archiveProducer entry bulk)).draw

/-- The archive variant performs the same draws and retains the raw
coordinates, marked key and field identity beside the exact screen jobs.
The field identity is the first word of the mounted field context. -/
theorem archive_draw {entry ctx : T} {R : Request N} {limit i field : ℕ} {bits tail : List Bool}
    (bulk : Bool) (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (hit : BitPrivateRankInput.rankInput R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope bits =
      some (i, tail)) :
    ∃ used work, bits = used ++ tail ∧
      (archiveGenerator entry bulk).Exec (state (Trial.request (.pair (num field) ctx) R) true)
        (state (retainedValue bulk field R i) (Trial.got R i)) used work := by
  obtain ⟨used, split, read⟩ := Trial.Sample.run ready.2.2.1 ready.2.1 hit
  have size := BitYSource.Rank.drawn (s := R.s) hit
  have build := TreeIO.one (archive_produce_run bulk ready size)
  exact ⟨used, _, split, by simpa only [archiveGenerator, List.append_nil] using read.seq build.draw⟩

end BandCandidateCm

#print axioms BandCandidateCm.draw
#print axioms BandCandidateCm.homogeneous_value
#print axioms BandCandidateCm.forwarded
#print axioms BandCandidateCm.occupied_norms
#print axioms BandCandidateCm.rank_length
#print axioms BandCandidateCm.fee_le
#print axioms BandCandidateCm.archive_draw
