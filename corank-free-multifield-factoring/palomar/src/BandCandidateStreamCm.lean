/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandCandidateCm
public import BitTapeDFSLoop
public import BitTapeFairPrefix
import all BitTapeDFSLoop
import all BitTapeFairPrefix

public section

/-! The countdown drives online rank trials or rank-and-screen trials.
Each output is copied once into a separate reversed tape. A single
final pass writes the self-delimiting tree frames in trial order. -/
noncomputable section
namespace BandCandidateStreamCm

open BitTape
open BitXCode (T)
open TreeIO (state tape)

inductive Extra where
  | origin | count | reverse | output
  deriving DecidableEq

instance : Fintype Extra :=
  ⟨{.origin, .count, .reverse, .output}, by intro e; cases e <;> simp⟩

abbrev Tape := Pair.Port ⊕ Extra

private def localLink : Link Pair.Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i port h; cases h; rfl
  backward := by
    rintro (i | _) j h
    · cases h
      rfl
    · cases h

@[expose] def defaultState : Store Pair.Port Cell :=
  Pair.setup [] [] [] []

def bank (origin : T) (n : ℕ) (rev out : List Cell) (workspace : Store Pair.Port Cell) :
    Store Tape Cell
  | .inl i => workspace i
  | .inr .origin => tape origin
  | .inr .count => Arena.tally n
  | .inr .reverse => rev
  | .inr .output => out

private def pairLink (srcPort dstPort : Tape) (distinct : srcPort ≠ dstPort) : Link Bool Tape where
  toSlot | false => some srcPort | true => some dstPort
  fromSlot p := if p = srcPort then some false else if p = dstPort then some true else none
  forward := by intro i p h; cases i <;> cases h <;> simp [Ne.symm distinct]
  backward := by intro p i h; split_ifs at h <;> simp_all

private def revBank (src dst : List Cell) : Store Bool Cell
  | false => src
  | true => dst

private def revRule : Rule Bool Cell Bool
  | false, _ => (false, fun _ => .stay)
  | true, view =>
      match view false with
      | none => (false, fun _ => .stay)
      | some c => (true, fun i => if i then .push c else .pop)

private theorem revRun (src dst : List Cell) :
    Runs revRule true (revBank src dst) false (revBank [] (src.reverse ++ dst)) (src.length + 1) := by
  induction src generalizing dst with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c src ih =>
    have move : Runs revRule true (revBank (c :: src) dst) true (revBank src (c :: dst)) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact (move.trans (ih (c :: dst))).mono (by omega)

private def reverse (srcPort dstPort : Tape) (distinct : srcPort ≠ dstPort) : Block Tape :=
  (pairLink srcPort dstPort distinct).call revRule true false (fun _ => rfl)

private theorem reverse_exec {srcPort dstPort : Tape} (distinct : srcPort ≠ dstPort)
    {m s : Store Tape Cell} {src dst : List Cell}
    (source : m srcPort = src) (dest : m dstPort = dst)
    (emptied : s srcPort = []) (saved : s dstPort = src.reverse ++ dst)
    (other : ∀ p, p ≠ srcPort → p ≠ dstPort → m p = s p) :
    (reverse srcPort dstPort distinct).Exec m s (src.length + 1) := by
  apply (pairLink srcPort dstPort distinct).invoke (fun _ => rfl) (revRun src dst)
  · intro i
    cases i
    · exact source.symm
    · exact dest.symm
  · intro i
    cases i
    · exact emptied.symm
    · exact saved.symm
  · intro p absent
    apply other p
    · intro e
      subst p
      simp [pairLink] at absent
    · intro e
      subst p
      simp [pairLink, Ne.symm distinct] at absent

private def prepare : Block Tape :=
  (Block.copy (.inr .origin) (.inl .x) (by decide)).seq (localLink.subcall Elliptic.wake)

private theorem prepare_exec (x : T) (n : ℕ) (rev out : List Cell) :
    prepare.Exec (bank x n rev out defaultState) (bank x n rev out (state x true))
      (3 * (tape x).length + 6) := by
  let unarmed := bank x n rev out (state x false)
  have copied := Block.copy_exec (i := (Sum.inr Extra.origin : Tape)) (j := .inl .x)
    (m := bank x n rev out defaultState) (s := unarmed) (a := tape x)
    (by decide) rfl rfl rfl (by
      rintro (p | p) h
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases p <;> rfl)
  have wake := localLink.subrun (Elliptic.wake_exec x) (m := unarmed) (s := bank x n rev out (state x true))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | p) h
      · cases h
      · cases p <;> rfl)
  exact (copied.seq wake).mono (by omega)

private def tick : Block Tape :=
  Order.Control.one fun _ port => if port = .inr .count then .pop else .stay

private def collect : Block Tape :=
  ((reverse (.inl .x) (.inr .reverse) (by decide)).seq (Block.clear (.inl .second))).seq tick

private theorem collect_exec (x y : T) (n : ℕ) (active : Bool) (rev out : List Cell) :
    collect.Exec (bank x (n+1) rev out (state y active))
      (bank x n ((tape y).reverse ++ rev) out defaultState)
      ((tape y).length + (BitTape.Compact.bin active.toNat).length + 6) := by
  let moved := bank x (n + 1) ((tape y).reverse ++ rev) out (Pair.setup [] [] [] (BitTape.Compact.bin active.toNat))
  let clear := bank x (n + 1) ((tape y).reverse ++ rev) out defaultState
  have moved_run := reverse_exec (srcPort := (Sum.inl Pair.Port.x : Tape)) (dstPort := .inr .reverse)
    (m := bank x (n+1) rev out (state y active)) (s := moved) (src := tape y) (dst := rev)
    (by decide) rfl rfl rfl rfl (by
      rintro (p | p) a b <;> cases p <;> first | rfl | cases (a rfl) | cases (b rfl))
  have cleared := Block.clear_exec (m := moved) (s := clear) (a := BitTape.Compact.bin active.toNat) (.inl .second)
    rfl rfl (by
      rintro (p | p) h
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases p <;> rfl)
  have ticked : tick.Exec clear (bank x n ((tape y).reverse ++ rev) out defaultState) 1 := by
    apply Order.Control.exec
    rintro (_ | p) <;> first | rfl | cases p <;> rfl
  exact ((moved_run.seq cleared).seq ticked).mono (by omega)

def lap (P : Draw.Block Pair.Port) : Draw.Block Tape :=
  (prepare.draw.seq (localLink.drawSub P)).seq collect.draw

@[expose] def lapFee (x y : T) (active : Bool) (work : ℕ) :=
  3 * (tape x).length + 6 + 1 + work + 1 +
    (tape y).length + (BitTape.Compact.bin active.toNat).length + 6

theorem lap_exec (P : Draw.Block Pair.Port) {x y : T} {active : Bool}
    {coins : List Bool} {work : ℕ} (step : P.Exec (state x true) (state y active) coins work)
    (n : ℕ) (rev out : List Cell) :
    (lap P).Exec (bank x (n+1) rev out defaultState)
      (bank x n ((tape y).reverse ++ rev) out defaultState) coins (lapFee x y active work) := by
  have local_run := localLink.drawRun step
    (m := bank x (n + 1) rev out (state x true)) (s := bank x (n + 1) rev out (state y active))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | p) h
      · cases h
      · cases p <;> rfl)
  have r := ((prepare_exec x (n + 1) rev out).draw.seq local_run).seq
    (collect_exec x y n active rev out).draw
  simpa only [lap, lapFee, List.nil_append, List.append_nil, Nat.add_assoc] using r

@[expose] def frames (rows : List T) : List Cell := rows.flatMap tape

inductive Rounds (P : Draw.Block Pair.Port) (x : T) :
    ℕ → Stream → List T → List Bool → ℕ → Prop where
  | stop (w : Stream) : Rounds P x 0 w [] [] 0
  | next {n w y active coins work rows suffix later}
      (run : P.Exec (state x true) (state y active) coins work)
      (covered : Draw.Covers w 0 coins)
      (tail : Rounds P x n (Fair.drop coins.length w) rows suffix later) :
      Rounds P x (n+1) w (y :: rows) (coins ++ suffix) (lapFee x y active work + 2 + later)

theorem Rounds.covers {P : Draw.Block Pair.Port} {x : T} {n w rows coins work}
    (trace : Rounds P x n w rows coins work) : Draw.Covers w 0 coins := by
  induction trace with
  | stop => trivial
  | next _ frontCover _ tail =>
    exact Draw.covers_append.mpr ⟨frontCover, by simpa using (Fair.covers_drop _ _ _ _).mp tail⟩

theorem Rounds.travel {P : Draw.Block Pair.Port} {x : T} {n w rows coins work}
    (trace : Rounds P x n w rows coins work) (rev out : List Cell) :
    (lap P).Travel (.inr .count) (bank x n rev out defaultState)
      (bank x 0 ((frames rows).reverse ++ rev) out defaultState) coins work := by
  induction trace generalizing rev with
  | stop => exact Draw.Runs.refl _ _
  | @next n w y active coins work rows suffix later run _ tail ih =>
    have lap_paid := (lap_exec P run n rev out).travel (i := .inr .count) (by simp [bank, Arena.tally])
    have rest := ih ((tape y).reverse ++ rev)
    simpa only [frames, List.flatMap_cons, List.reverse_append, List.append_assoc] using lap_paid.trans rest

def block (P : Draw.Block Pair.Port) : Draw.Block Tape :=
  ((lap P).again (.inr .count)).seq (reverse (.inr .reverse) (.inr .output) (by decide)).draw

theorem Rounds.exec {P : Draw.Block Pair.Port} {x : T} {n w rows coins work}
    (trace : Rounds P x n w rows coins work) :
    (block P).Exec (bank x n [] [] defaultState) (bank x 0 [] (frames rows) defaultState)
      coins (work + 1 + 1 + ((frames rows).length + 1)) := by
  have loop := (trace.travel [] []).exit (by rfl)
  rw [List.append_nil] at loop
  have finish := reverse_exec (srcPort := (Sum.inr Extra.reverse : Tape)) (dstPort := .inr .output)
    (m := bank x 0 (frames rows).reverse [] defaultState)
    (s := bank x 0 [] (frames rows) defaultState)
    (src := (frames rows).reverse) (dst := []) (by decide) rfl rfl rfl
    (by simp [bank]) (by
      rintro (_ | p) a b <;> first | rfl | cases p <;> first | rfl | cases (a rfl) | cases (b rfl))
  simpa only [block, List.length_reverse, List.append_nil] using loop.seq finish.draw

private theorem rank_prefix {N : ℕ} (R : BitYSource.Rank.Request N) (w : Stream) :
    ∃ i, BitPrivateRankInput.rankInput R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope
      (BitZFair.readPrefix (BitYSource.Rank.width R.s) w) = some (i, []) ∧
      i < 2 ^ BitYSource.Rank.width R.s := by
  let d := BitYSource.Rank.width R.s
  let bits := BitZFair.readPrefix d w
  have len : bits.length = d := List.length_ofFn
  obtain ⟨word, tail, read⟩ := FairKalaiIndex.enough_word bits (by rw [len])
  have length := KalaiExactCoin.read_word_length read
  have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
  subst tail
  let i := KalaiExactCoin.binaryDecode d word
  refine ⟨i.val, ?_, i.isLt⟩
  rw [← Trial.Sample.reads R.s]
  simp only [Trial.Sample.reader, SmallFactorFairBlocks.digit, FairCursorLaw.mapped,
    FairStoppedSuffix.Reader.execute_bind, FairKalaiIndex.word_read]
  rw [show KalaiExactCoin.readWord (BitYSource.Rank.width R.s)
    (BitZFair.readPrefix (BitYSource.Rank.width R.s) w) = some (word, []) from read]
  rfl

@[expose] noncomputable def trialFee {N : ℕ} (entry ctx : T) (bulk : Bool) (R : BitYSource.Rank.Request N)
    (limit : ℕ) : ℕ :=
  3 * (tape (Trial.request ctx R)).length + 6 + 1 +
    BandCandidateCm.feeCeiling entry ctx bulk R limit + 1 +
    BandCandidateCm.jobWidth N limit + 1 + 6 + 2

private theorem lap_le {N limit i : ℕ} {entry ctx : T} {R : BitYSource.Rank.Request N}
    (bulk : Bool) (ready : Trial.Ok entry ctx R limit) (rank : i < 2 ^ BitYSource.Rank.width R.s) :
    lapFee (Trial.request ctx R) (BandCandidateCm.value bulk R i) (Trial.got R i)
      (BandCandidateCm.fee entry ctx bulk R i limit) + 2 ≤ trialFee entry ctx bulk R limit := by
  have size := Nat.size_le.mpr rank
  have program := BandCandidateCm.fee_le bulk ready size
  have data := BandCandidateCm.value_width bulk ready.2.2.1 size
  have flag (active : Bool) : (BitTape.Compact.bin active.toNat).length ≤ 1 := by cases active <;> decide
  have verdict := flag (Trial.got R i)
  simp only [lapFee, trialFee, TreeIO.tape_len] at *
  omega

private theorem frames_le {N limit : ℕ} {R : BitYSource.Rank.Request N}
    (bulk : Bool) (ready : R.sized limit) {ranks : List ℕ}
    (valid : ∀ i ∈ ranks, i < 2 ^ BitYSource.Rank.width R.s) :
    (frames (ranks.map (BandCandidateCm.value bulk R))).length ≤
      ranks.length * BandCandidateCm.jobWidth N limit := by
  induction ranks with
  | nil => simp [frames]
  | cons i ranks ih =>
    have hd := BandCandidateCm.value_width bulk ready (Nat.size_le.mpr (valid i List.mem_cons_self))
    have tl := ih (fun j hj => valid j (List.mem_cons_of_mem _ hj))
    simp only [frames, List.map_cons, List.flatMap_cons, List.length_append, List.length_cons,
      TreeIO.tape_len, Nat.succ_mul] at tl ⊢
    omega

/-- Every fair stream reaches the fixed-count proposal loop for this
strip. The output contains one frame per attempted rank, including
empty frames for padding and failed primitive-point guards. -/
theorem all_draws {N limit : ℕ} {entry ctx : T} {R : BitYSource.Rank.Request N}
    (bulk : Bool) (ready : Trial.Ok entry ctx R limit) (n : ℕ) (w : Stream) :
    ∃ (ranks : List ℕ) (coins : List Bool) (work : ℕ),
      Rounds (BandCandidateCm.generator entry bulk) (Trial.request ctx R) n w
        (ranks.map (BandCandidateCm.value bulk R)) coins work ∧
      ranks.length = n ∧ coins.length = n * BitYSource.Rank.width R.s ∧
      (∀ i ∈ ranks, i < 2 ^ BitYSource.Rank.width R.s) ∧
      work ≤ n * trialFee entry ctx bulk R limit := by
  induction n generalizing w with
  | zero => exact ⟨[], [], 0, .stop w, rfl, by simp, by simp, by simp⟩
  | succ n ih =>
    let d := BitYSource.Rank.width R.s
    let bits := BitZFair.readPrefix d w
    obtain ⟨i, got, hi⟩ := rank_prefix R w
    obtain ⟨used, consumed, seen⟩ := BandCandidateCm.draw bulk ready got
    have same : bits = used := by simpa only [List.append_nil] using consumed
    subst used
    have cover : Draw.Covers w 0 bits := by
      unfold bits BitZFair.readPrefix
      rw [Fair.covers_ofFn]
      funext j
      simp [BitZFair.cut, Fair.drop]
    obtain ⟨ranks, coins, work, next, count, spent, bounded, paid⟩ := ih (Fair.drop bits.length w)
    refine ⟨i :: ranks, bits ++ coins, _, .next seen cover next, by simp [count], ?_, ?_, ?_⟩
    · have len : bits.length = d := List.length_ofFn
      rw [List.length_append, len, spent, Nat.succ_mul, Nat.add_comm]
    · intro j found
      rcases List.mem_cons.mp found with rfl | inRest
      · exact hi
      · exact bounded j inRest
    · rw [Nat.succ_mul]
      have charge := lap_le bulk ready hi
      omega

theorem mounted_draws {N limit : ℕ} {entry ctx : T} {R : BitYSource.Rank.Request N}
    (bulk : Bool) (ready : Trial.Ok entry ctx R limit) (n : ℕ) (w : Stream) :
    ∃ (ranks : List ℕ) (coins : List Bool) (work : ℕ), ranks.length = n ∧ coins.length = n * BitYSource.Rank.width R.s ∧
      Draw.Covers w 0 coins ∧
      work ≤ n * trialFee entry ctx bulk R limit + n * BandCandidateCm.jobWidth N limit + 3 ∧
      (block (BandCandidateCm.generator entry bulk)).Exec
        (bank (Trial.request ctx R) n [] [] defaultState)
        (bank (Trial.request ctx R) 0 [] (frames (ranks.map (BandCandidateCm.value bulk R))) defaultState)
        coins work := by
  obtain ⟨ranks, coins, _, trace, count, budget, fits, paid⟩ := all_draws bulk ready n w
  have widthBound := frames_le bulk ready.2.2.1 fits
  rw [count] at widthBound
  exact ⟨ranks, coins, _, count, budget, trace.covers, by omega, trace.exec⟩

end BandCandidateStreamCm

#print axioms BandCandidateStreamCm.Rounds.exec
#print axioms BandCandidateStreamCm.Rounds.covers
#print axioms BandCandidateStreamCm.mounted_draws
