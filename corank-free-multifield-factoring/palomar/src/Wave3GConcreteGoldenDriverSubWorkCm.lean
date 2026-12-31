/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowDriverCm
public import Wave3GCRTSparseClock
public import BitTapePreHitMainCompare
public import BitTapePickFoldRun
public import BitTapeSweep
public import Batteries.Tactic.OpenPrivate
import all BitTapePreHitMainCompare
import all BitTapePickFoldRun
import all BitTapeSweep
public import PrivateMixedDriverTailCm
import all PrivateMixedDriverTailCm
public import PrivateMixedScalarRecoveryCm
import all PrivateMixedScalarRecoveryCm
public import RetainedScalarViewCm
public import ReachedPrivateRecoveryQueueCm
import all ReachedPrivateRecoveryQueueCm
public import PrivateRecipeResetCm
import all PrivateRecipeResetCm
public import ReachedCRTOutcomeCloseCm
import all ReachedCRTOutcomeCloseCm
public import ReachedCRTProductCloseCm
import all ReachedCRTProductCloseCm
public import CompactFactorReturnCm
import all CompactFactorReturnCm
public import CompletedPrivateQuotaGateCm
import all CompletedPrivateQuotaGateCm

public section

/-! Sub-block work-bounded execution wrappers for `ReachedNarrowDriverCm.fixedBlock`
(Part 1 of `Wave3GConcreteGoldenDriverWorkCm`). -/
noncomputable section
namespace Wave3GConcreteGoldenDriverWorkCm

open Filter BitTape BitXCode BitYBackend BitTape.Packing
open NativeMixedLedger (Family)
open InitialMainSignedLedgerCm (ReachedRow)
open PostPeelSignedArchiveCm (SignedRow)
open ExpandedLedgerSurveyCm (Record rows frame row cost info sortedRows)
open DescendantExpandedSparseCm (sparseCoins sparseAnswer gateFee frameFee)
open PrivateMixedDriverTailCm (Ledger)
open scoped Classical

open PrivateMixedDriverTailCm (reject)
open private compactLink failRule from PrivateMixedDriverTailCm
open private orient once copyRows foldWire copyAnswer copyStatus picking tapeLink
  from PrivateMixedScalarRecoveryCm
open RetainedScalarViewCm (fast)
open private field from ReachedPrivateRecoveryQueueCm
open private cold arm swept cleared armed reset_descriptor readyScratch matched
  from PrivateRecipeResetCm
open private product publicLink addFlag copy clear root divisor early failed
  publicBank from ReachedCRTOutcomeCloseCm
open private useField useReturn from ReachedCRTProductCloseCm
open private cleanup_exec from CompactFactorReturnCm
open private program fee from CompletedPrivateQuotaGateCm

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 140000

/-! ### Section 1. Generic Tape-Growth, Replay, Quota-Gate, & Sparse-Reply Bounds -/

theorem drawRuns_length {I Q : Type} {P : Draw.Rule I Cell Q} {q r : Q}
    {m s : Store I Cell} {bs : List Bool} {n : ℕ}
    (h : Draw.Runs P q m r s bs n) (i : I) : (s i).length ≤ (m i).length + n := by
  induction h with
  | refl => exact le_rfl
  | @single q m r s bs b eq =>
    have e := congrArg (fun v => v.2.1 i) eq
    change ((let z := P q (peek m); z.2 (if z.1 then b else false)).2 i).act (m i) = s i at e
    rw [← e]
    cases ((let z := P q (peek m); z.2 (if z.1 then b else false)).2 i) <;> simp [Cmd.act]
    omega
  | trans _ _ a b => omega
  | mono _ e a => omega

theorem drawBlock_exec_length {I : Type} {P : Draw.Block I} {m s : Store I Cell}
    {bs : List Bool} {n : ℕ} (h : P.Exec m s bs n) (i : I) :
    (s i).length ≤ (m i).length + n :=
  drawRuns_length h (.inl i)

theorem fieldConfigReplay_price_le {I : Type} (m : Store I Cell) (ps : List I) (M : ℕ)
    (hM : ∀ i ∈ ps, (m i).length ≤ M) :
    FieldConfigReplayCm.price m ps ≤ (3 * M + 5) * ps.length + 1 := by
  induction ps with
  | nil => simp [FieldConfigReplayCm.price]
  | cons p ps ih =>
    have h1 := hM p List.mem_cons_self
    have h2 := ih (fun i hi => hM i (List.mem_cons_of_mem _ hi))
    simp only [FieldConfigReplayCm.price, List.length_cons, Nat.mul_add, Nat.mul_one] at h2 ⊢
    omega

theorem sparseAnswer_length_le (rs : List Record) {n : ℕ} (positive : 0 < n)
    (fit : n ≤ (rows rs).length) (fair : Stream) (cursor : ℕ) :
    ((sparseAnswer rs positive fit fair cursor).getD []).length ≤ rs.length := by
  unfold sparseAnswer
  dsimp only
  let pattern := LedgerWiedemannCm.rowPattern (rows rs) (ExpandedLedgerSurveyCm.sortedRows rs)
  let packet := DescendantExpandedSparseCm.sparsePacket rs n fair cursor
  let mark := PrivatePrefixSparseCm.mark pattern positive fit packet.1
  let seed := AutoField.seed mark
  let vectors := Law.seeds seed pattern ((), packet.2)
  have hPosW : 0 < SparseSolverField.width (Fintype.card (Fin (rows rs).length)) := by
    apply SparseSolverField.width_pos
    rw [Fintype.card_fin]
    exact Nat.lt_of_lt_of_le positive fit
  have hCan := BitSparseCost.canonical_value seed hPosW pattern mark vectors
  change ((BitSparseCost.canonical seed pattern mark vectors).reply.getD []).length ≤ rs.length
  rw [hCan]
  cases SparseFiniteSolver.execute (Pick.Live.matrix (LedgerWiedemannCm.rowMount (rows rs)))
      seed.basis mark vectors with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    have hCoordLen : ∀ {k : ℕ} (v : Fin k → ZMod 2), (SparseSequentialProducts.coordinates v).length = k := by
      intro k v
      simp [SparseSequentialProducts.coordinates]
    rw [hCoordLen, Fintype.card_fin]
    simp [rows]

def quotaGateCap (nSz qSz : ℕ) : ℕ :=
  let y := 2 * qSz + 2
  let steps := (BitXCursor.Heap.mountOps program).length + 9 * nSz + 11 * qSz + 15 + 12 + 8 +
    (93 * (38 * qSz + 50) + 6)
  (2 * y + 1) + 1 + (Arena.segmentCost nSz y steps + 1 + Extract.price (nSz + y + steps) 0 1 steps)

theorem quotaGate_price_le (n q nSz qSz : ℕ) (hn : n.size ≤ nSz) (hq : q.size ≤ qSz) :
    CompletedPrivateQuotaGateCm.price n q ≤ quotaGateCap nSz qSz := by
  unfold CompletedPrivateQuotaGateCm.price quotaGateCap Pair.cost Pack.price
  have hY : (BitYBatch.pack q 0).size ≤ 2 * qSz + 2 := by
    rw [BitYBatch.size_pack]
    have h0 : (0 : ℕ).size = 0 := by decide
    omega
  have hSteps : BitZGate.fuel program n q (fee n q) ≤
      (BitXCursor.Heap.mountOps program).length + 9 * nSz + 11 * qSz + 15 + 12 + 8 +
        (93 * (38 * qSz + 50) + 6) := by
    unfold BitZGate.fuel fee
    have hMin : min q.size n.size ≤ qSz := (min_le_left _ _).trans hq
    omega
  have hOut1 : (0 : ℕ).size = 0 := by decide
  have hOut2 : ((decide (q ≤ n)).toNat).size ≤ 1 := by
    cases decide (q ≤ n) <;> decide
  dsimp only
  rw [hOut1]
  unfold Arena.segmentCost Boot.price Arena.work Arena.tick Extract.price Arena.price
  gcongr

/-! ### Section 2. Explicit-Work Wrappers for Driver Sub-Blocks -/

theorem reject_exec_bounded (N : ℕ) (c : ReachedRecoverStageCm.Scratch)
    (live : Store PrivateMixedRecoveryTailCm.Live Cell) (s : PrivateMixedRecoveryTailCm.Local)
    (comp : s.compact = ReachedRecoverStageCm.initial N c) :
    reject.Exec (PrivateMixedDriverTailCm.bank live s [])
      (PrivateMixedDriverTailCm.bank live {s with compact := Compact.output N none} [])
      (1 + 1 + (c.index.length + c.limit.length + c.clock.length + 8)) := by
  let mid := Compact.setup (Compact.bin N) c.index c.limit c.clock [] [.bit false]
  have first : (Order.Control.one failRule).Exec (PrivateMixedDriverTailCm.bank live s [])
      (PrivateMixedDriverTailCm.bank live {s with compact := mid} []) 1 := by
    apply Order.Control.exec
    rintro ((_|(i|p))|u)
    · rfl
    · cases i <;> simp [PrivateMixedDriverTailCm.bank, PrivateMixedRecoveryTailCm.bank,
        failRule, Cmd.act, comp, ReachedRecoverStageCm.initial, mid, Compact.setup]
    · rcases p with _|(_|(_|_)) <;> rfl
    · cases u; rfl
  have cleared := compactLink.subrun (cleanup_exec N c.index c.limit c.clock none)
    (m := PrivateMixedDriverTailCm.bank live {s with compact := mid} [])
    (s := PrivateMixedDriverTailCm.bank live {s with compact := Compact.output N none} [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_|(i|p))|u) absent
      · rfl
      · have same := compactLink.forward i (PrivateMixedDriverTailCm.compactAt i) rfl
        change compactLink.fromSlot (PrivateMixedDriverTailCm.compactAt i) = none at absent
        rw [same] at absent
        cases absent
      · rcases p with _|(_|(_|_)) <;> rfl
      · cases u; rfl)
  exact first.seq cleared

theorem scalarRecovery_exec_bounded {N : ℕ} [NeZero N] (big : 1 < N)
    (live : Store PrivateMixedRecoveryTailCm.Live Cell) (startSeed : ZMod N)
    (field lo hi limit w : ℕ) (rs : List (ReachedRow N)) (reply : Pick.Answer)
    (resident : live PrivateMixedScalarRecoveryCm.retainedAt = (batch (ReachedRow.output field lo hi) rs).reverse)
    (answer : live PrivateMixedSparsePortCm.answerPort = Validate.binary w reply)
    (status : live PrivateMixedSparsePortCm.statusPort = [.bit reply.isSome])
    (room : N.size + 2 ≤ limit) (ctx : TreeIO.width (BitXCode.num N.size) ≤ limit)
    (fits : ∀ r ∈ rs, TreeIO.width (r.output field lo hi) ≤ limit ∧
      (RetainedScalarViewCm.emitted ⟨N, Nat.zero_lt_of_lt big, field, lo, hi, r⟩).length ≤ limit)
    (hReplyLen : (reply.getD []).length ≤ rs.length) :
    let previous := PrivateMixedScalarRecoveryCm.bank live (Once.bank (TreeIO.tape (BitXCode.num N.size)) []) []
    let choices := rs.map (fun r => some r.row.original.scalar)
    ∃ out cost, PrivateMixedScalarRecoveryCm.block.Exec (PrivateMixedScalarRecoveryCm.waiting previous startSeed) out cost ∧
      cost ≤
        (4 * (rs.length * (limit + 1)) + 8 +
          Walk.price fast.code (fast.fee limit) rs.length) +
        (10 * (rs.length * (w + 4)) + 30 * (rs.length * (limit + 1)) +
          Pick.Fold.steps N rs.length + 50 * rs.length + 80) ∧
      out PrivateMixedScalarRecoveryCm.privateAt =
        Pick.Scalar.num N.size (SelectedRationalRootsCm.privateRoot startSeed choices reply).val ∧
      ∀ i, out (.inl (.inl i)) = live i := by
  intro previous choices
  let raw := batch (ReachedRow.output field lo hi) rs
  let ctxCode := TreeIO.tape (BitXCode.num N.size)
  let encoded := LedgerSelectedRowsCm.source (rs.map (fun r => Tickets.plain N.size [r.row.original.scalar.val]))
  let s (x y : List Cell) := PrivateMixedScalarRecoveryCm.bank live (Once.bank ctxCode x) y
  have copied := Block.copy_exec (.inl PrivateMixedScalarRecoveryCm.retainedAt : PrivateMixedScalarRecoveryCm.Tape)
    (.inr (.inr ())) (by nofun) (m := s [] []) (s := s [] raw.reverse) resident rfl rfl (by
      rintro (_|(_|u)) h
      · rfl
      · rfl
      · cases u; exact (h rfl).elim)
  have load := orient.subrun (PrivateRowChronologyCm.flush_exec raw [])
    (m := s [] raw.reverse) (s := s raw [])
    (by intro b; cases b <;> rfl)
    (by intro b; cases b; rfl; exact List.append_nil _)
    (by
      rintro (_|(p|u)) h
      · rfl
      · cases p <;> first | rfl | cases h
      · cases u; cases h)
  have viewRun := RetainedScalarViewCm.reached N field lo hi limit (Nat.zero_lt_of_lt big) rs room ctx fits
  have viewed := once.subrun viewRun (m := s raw []) (s := s encoded [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|(_|u)) h
      · rfl
      · cases h
      · cases u; rfl)
  have hViewExec := (copied.seq load).seq viewed
  let after := s encoded []
  have made := tapeLink.subrun hViewExec
    (m := PrivateMixedScalarRecoveryCm.waiting previous startSeed)
    (s := PrivateMixedScalarRecoveryCm.waiting after startSeed)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) h; cases h; rfl)
  have viewEq : after PrivateMixedScalarRecoveryCm.viewAt =
      LedgerSelectedRowsCm.source (SelectedRationalRootsCm.scalarView choices) := by
    simp only [after, s, PrivateMixedScalarRecoveryCm.viewAt, PrivateMixedScalarRecoveryCm.bank,
      SelectedRationalRootsCm.scalarView, choices, List.map_map]
    rfl
  let a := Validate.binary w reply
  let flag := [Cell.bit reply.isSome]
  let words := SelectedRationalRootsCm.scalarView choices
  let accumulator := Pick.Fold.bank (Pick.Scalar.num N.size startSeed.val) (Pick.Scalar.num N.size N) [] []
  let base (x y : List Cell) := PrivateMixedScalarRecoveryCm.finishBank after
    (SelectedRationalRootsCm.bank (picking x y) accumulator)
  have saved : copyAnswer.Exec (PrivateMixedScalarRecoveryCm.waiting after startSeed) (base a [])
      (3 * a.length + 4) := by
    unfold copyAnswer
    exact @Block.copy_exec _ (Classical.decEq _) _ _ _ _ _ _ answer rfl rfl (by
      rintro (_|((_|i)|_)) h
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (h rfl).elim
      · rfl)
  have clipped : copyStatus.Exec (base a []) (base a flag) (3 * flag.length + 4) := by
    unfold copyStatus
    exact @Block.copy_exec _ (Classical.decEq _) _ _ _ _ _ _ status rfl rfl (by
      rintro (_|((_|i)|_)) h
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (h rfl).elim
      · rfl)
  let resultStore := SelectedRationalRootsCm.bank
    (SelectedRationalRootsCm.drained (LedgerSelectedRowsCm.output words reply))
    (Pick.Fold.bank (Pick.Scalar.num N.size startSeed.val) (Pick.Scalar.num N.size N) []
      (Pick.Scalar.num N.size (SelectedRationalRootsCm.privateRoot startSeed choices reply).val))
  let out := PrivateMixedScalarRecoveryCm.finishBank after
    (fun p => if p = .inl (some .data) then [] else resultStore p)
  have used := foldWire.subrun (SelectedRationalRootsCm.private_exec big w startSeed choices reply)
    (m := base a flag) (s := out)
    (by
      rintro ((_|i)|p)
      · rfl
      · cases i <;> first | rfl | exact viewEq.symm
      · cases p <;> rfl)
    (by
      rintro ((_|i)|p)
      · rfl
      · cases i <;> first | rfl | exact viewEq.symm
      · cases p <;> rfl)
    (by
      rintro (_|((_|i)|_)) no
      · rfl
      · cases no
      · cases i <;> first | rfl | cases no
      · cases no)
  have hFoldExec := (saved.seq clipped).seq used
  have hRawLen : raw.length ≤ rs.length * (limit + 1) := by
    have hAux : ∀ xs : List (ReachedRow N), (∀ r ∈ xs, TreeIO.width (r.output field lo hi) ≤ limit) →
        (batch (ReachedRow.output field lo hi) xs).length ≤ xs.length * (limit + 1) := by
      intro xs hxs
      induction xs with
      | nil => simp [batch]
      | cons r xs ih =>
        have h1 := hxs r List.mem_cons_self
        have h2 := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
        simp only [batch, List.flatMap_cons, List.length_append, Packing.segment, TreeIO.tape_len,
          List.length_cons, List.length_nil, Nat.add_mul, one_mul] at h2 ⊢
        omega
    exact hAux rs (fun r hr => (fits r hr).1)
  have hAnsLen : a.length ≤ rs.length * (w + 4) + 1 := by
    unfold a Validate.binary
    cases reply with
    | none => simp
    | some xs =>
      simp only [Option.getD_some] at hReplyLen
      have hAux : ∀ ls : List (ℕ × ZMod 2),
          (BitTape.output w (Sparse.payloads (fun b => [decide (b ≠ 0)]) ls)).length = ls.length * (w + 4) := by
        intro ls
        induction ls with
        | nil => simp [BitTape.output, BitTape.block, Sparse.payloads]
        | cons x ls ih =>
          simp only [BitTape.output, BitTape.block, Sparse.payloads, List.map_cons, List.flatMap_cons,
            List.length_append, BitTape.length_stage, List.length_cons, List.length_nil,
            Nat.add_mul, one_mul] at ih ⊢
          omega
      rw [hAux]
      exact (Nat.mul_le_mul_right (w + 4) hReplyLen).trans (Nat.le_succ _)
  have hEncLen : (LedgerSelectedRowsCm.source words).length ≤ rs.length * limit := by
    have hSrcEq : LedgerSelectedRowsCm.source words =
        rs.flatMap (fun r => RetainedScalarViewCm.emitted ⟨N, Nat.zero_lt_of_lt big, field, lo, hi, r⟩) := by
      simp only [LedgerSelectedRowsCm.source, Pick.archive, words, SelectedRationalRootsCm.scalarView, choices,
        List.map_map, List.flatMap_map, RetainedScalarViewCm.emitted, SignedViewPayloadCm.frame,
        RetainedScalarViewCm.view, RetainedScalarViewCm.Item.value, Option.toList, List.map_cons, List.map_nil,
        Function.comp_def]
    rw [hSrcEq]
    have hAux : ∀ xs : List (ReachedRow N),
        (∀ r ∈ xs, (RetainedScalarViewCm.emitted ⟨N, Nat.zero_lt_of_lt big, field, lo, hi, r⟩).length ≤ limit) →
        (xs.flatMap fun r => RetainedScalarViewCm.emitted ⟨N, Nat.zero_lt_of_lt big, field, lo, hi, r⟩).length ≤
          xs.length * limit := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons r xs ih =>
        have h1 := hxs r List.mem_cons_self
        have h2 := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul] at h2 ⊢
        omega
    exact hAux rs (fun r hr => (fits r hr).2)
  have hWordCell : ∀ cs ∈ words, cs.length ≤ limit := by
    intro cs hcs
    simp only [words, SelectedRationalRootsCm.scalarView, choices, List.map_map, List.mem_map] at hcs
    obtain ⟨r, hr, rfl⟩ := hcs
    have hEm := (fits r hr).2
    have hLen : (Tickets.plain N.size [r.row.original.scalar.val]).length ≤
        (RetainedScalarViewCm.emitted ⟨N, Nat.zero_lt_of_lt big, field, lo, hi, r⟩).length := by
      simp only [RetainedScalarViewCm.emitted, SignedViewPayloadCm.frame, RetainedScalarViewCm.view,
        RetainedScalarViewCm.Item.value, Pick.record, Pick.header, ScaleRun.maskRow, bits,
        List.length_cons, List.length_append, List.length_map]
      have hEnc : ∀ ls : List Cell, ls.length ≤ (MaterializedLedgerDecode.encodePayload ls).length := by
        intro ls; induction ls with
        | nil => simp [MaterializedLedgerDecode.encodePayload]
        | cons c ls ih =>
          have hStep : (MaterializedLedgerDecode.encodePayload (c :: ls)).length =
              (MaterializedLedgerDecode.encodeCell c).length + (MaterializedLedgerDecode.encodePayload ls).length := by
            simp [MaterializedLedgerDecode.encodePayload]
          have hCell : 1 ≤ (MaterializedLedgerDecode.encodeCell c).length := by
            cases c with
            | bit b => cases b <;> decide
            | _ => decide
          simp only [List.length_cons]
          omega
      exact (hEnc _).trans (by omega)
    exact hLen.trans hEm
  have hChosenSub : ∀ cs ∈ LedgerSelectedRowsCm.chosen words reply, cs ∈ words := by
    intro cs hcs
    unfold LedgerSelectedRowsCm.chosen at hcs
    have hMem : ∀ {α : Type} (ls : List α) (ks : List (ℕ × ZMod 2)) (x : α),
        x ∈ Pick.chosen ls ks → x ∈ ls := by
      intro α ls ks x hx
      obtain ⟨⟨y, k⟩, hmem, hsome⟩ := List.mem_filterMap.mp hx
      have hy := (List.of_mem_zip hmem).1
      split_ifs at hsome
      cases hsome; exact hy
    exact hMem words (reply.getD []) cs hcs
  have hChosenLen : (LedgerSelectedRowsCm.chosen words reply).length ≤ rs.length := by
    have h1 := Pick.chosen_length words (reply.getD [])
    have hWL : words.length = rs.length := by simp [words, SelectedRationalRootsCm.scalarView, choices]
    exact h1.trans (le_of_eq hWL)
  have hEncodeLen : ∀ ls : List Cell, (MaterializedLedgerDecode.encodePayload ls).length ≤ 3 * ls.length := by
    intro ls; induction ls with
    | nil => simp [MaterializedLedgerDecode.encodePayload]
    | cons c ls ih =>
      have hStep : (MaterializedLedgerDecode.encodePayload (c :: ls)).length =
          (MaterializedLedgerDecode.encodeCell c).length + (MaterializedLedgerDecode.encodePayload ls).length := by
        simp [MaterializedLedgerDecode.encodePayload]
      have hCell : (MaterializedLedgerDecode.encodeCell c).length ≤ 3 := by
        cases c with
        | bit b => cases b <;> decide
        | _ => decide
      simp only [List.length_cons]
      omega
  have hPriceChosen : LedgerSelectedRowsCm.price (LedgerSelectedRowsCm.chosen words reply) ≤
      (LedgerSelectedRowsCm.chosen words reply).length * (6 * limit + 6) + 2 := by
    have hAux : ∀ ls : List (List Cell), (∀ cs ∈ ls, cs.length ≤ limit) →
        LedgerSelectedRowsCm.price ls ≤ ls.length * (6 * limit + 6) + 2 := by
      intro ls hls
      have h1 : (ls.map fun cs => (MaterializedLedgerDecode.encodePayload cs).length + 3).sum ≤
          ls.length * (3 * limit + 3) := by
        induction ls with
        | nil => simp
        | cons cs ls ih =>
          have hc := hEncodeLen cs |>.trans (Nat.mul_le_mul_left 3 (hls cs List.mem_cons_self))
          have hr := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]; omega
      have h2 : (LedgerSelectedRowsCm.framed ls).length ≤ ls.length * (3 * limit + 3) := by
        clear h1
        induction ls with
        | nil => simp [LedgerSelectedRowsCm.framed, MaterializedLedgerDecode.frame, BitTape.input, BitTape.block]
        | cons cs ls ih =>
          have hc := hEncodeLen cs |>.trans (Nat.mul_le_mul_left 3 (hls cs List.mem_cons_self))
          have hr := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          have hFr : LedgerSelectedRowsCm.framed (cs :: ls) =
              .mark :: .sep :: (bits (MaterializedLedgerDecode.encodePayload cs) ++ .last :: LedgerSelectedRowsCm.framed ls) := by
            simp [LedgerSelectedRowsCm.framed, MaterializedLedgerDecode.frame, BitTape.input, BitTape.block,
              BitTape.stage, BitTape.pack, BitTape.high, BitTape.low, BitTape.digits, BitTape.bits]
          rw [hFr]
          simp only [List.length_cons, List.length_append, bits, List.length_map, Nat.add_mul, one_mul]
          omega
      unfold LedgerSelectedRowsCm.price
      have hDist : ls.length * (6 * limit + 6) = ls.length * (3 * limit + 3) + ls.length * (3 * limit + 3) := by ring
      omega
    exact hAux _ (fun cs hcs => hWordCell cs (hChosenSub cs hcs))
  have hDecSteps : MaterializedLedgerDecode.steps 0 (SelectedRationalRootsCm.records words reply) ≤
      (LedgerSelectedRowsCm.chosen words reply).length * (4 * limit + 4) + 2 := by
    have hAux : ∀ ls : List (List Cell), (∀ cs ∈ ls, cs.length ≤ limit) →
        MaterializedLedgerDecode.steps 0 (ls.map fun cs => (0, cs)) ≤ ls.length * (4 * limit + 4) + 2 := by
      intro ls hls
      induction ls with
      | nil => simp [MaterializedLedgerDecode.steps]
      | cons cs ls ih =>
        have hc := hls cs List.mem_cons_self
        have hr := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, MaterializedLedgerDecode.steps, List.length_cons, Nat.add_mul, one_mul]; omega
    exact hAux _ (fun cs hcs => hWordCell cs (hChosenSub cs hcs))
  have hSelScalarsLen : (SelectedRationalRootsCm.selectedScalars choices reply).length ≤ rs.length := by
    have h1 : (SelectedRationalRootsCm.selectedScalars choices reply).length ≤
        (SelectedRationalRootsCm.chosen choices reply).length := List.length_filterMap_le _ _
    have h2 : (SelectedRationalRootsCm.chosen choices reply).length ≤ choices.length :=
      Pick.chosen_length choices (reply.getD [])
    have h3 : choices.length = rs.length := List.length_map _
    omega
  have hFoldPrice : Pick.Fold.price N.size (SelectedRationalRootsCm.selectedScalars choices reply).length ≤
      Pick.Fold.steps N rs.length :=
    Pick.Fold.steps_mono hSelScalarsLen
  have hWL : words.length = rs.length := by simp [words, SelectedRationalRootsCm.scalarView, choices]
  have hMulAns : (reply.getD []).length * (w + 4) ≤ rs.length * (w + 4) := Nat.mul_le_mul_right _ hReplyLen
  have hMulCh1 : (LedgerSelectedRowsCm.chosen words reply).length * (6 * limit + 6) ≤
      rs.length * (6 * limit + 6) := Nat.mul_le_mul_right _ hChosenLen
  have hMulCh2 : (LedgerSelectedRowsCm.chosen words reply).length * (4 * limit + 4) ≤
      rs.length * (4 * limit + 4) := Nat.mul_le_mul_right _ hChosenLen
  have hMulLim : rs.length * limit ≤ rs.length * (limit + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hMulDist1 : rs.length * (6 * limit + 6) = 6 * (rs.length * (limit + 1)) := by ring
  have hMulDist2 : rs.length * (4 * limit + 4) = 4 * (rs.length * (limit + 1)) := by ring
  have hFoldExec' : PrivateMixedScalarRecoveryCm.foldBlock.Exec
      (PrivateMixedScalarRecoveryCm.waiting after startSeed) out _ := hFoldExec
  refine ⟨out, _, made.seq hFoldExec', ?_, rfl, fun _ => rfl⟩
  simp only [SelectedRationalRootsCm.fee, LedgerSelectedRowsCm.selectionPrice, Pick.Filter.price,
    List.length_reverse, flag, List.length_singleton]
  dsimp only [words, a, raw] at *
  omega

private theorem recipeKeyWork_le (bs : List Bool) :
    ResidentRecipeKeyCm.work bs ≤ 5 * bs.length + 1 := by
  induction bs with
  | nil => simp [ResidentRecipeKeyCm.work]
  | cons b bs ih =>
    cases b <;> simp [ResidentRecipeKeyCm.work] <;> omega

theorem reset_exec_bounded {N : ℕ} (c : PrivateRecipeResetPortsCm.Context)
    (before : Store PrivateMixedSignedHandoffCm.Loader Cell) (stable : PrivateRecipeResetCm.Stable c before)
    (q : SelectedSignedFieldPacketCm.Recipe N) (rows : List SignedRow)
    (w : ℕ) (reply : Pick.Answer) (rest tail : List Cell)
    (sealed : c.archive = (PostPeelSignedArchiveCm.stream rows).reverse)
    (packets : before ReachedSignedFieldLoadCm.packetAt = tail) :
    ∃ tailCost,
      PrivateRecipeResetCm.block.Exec (PrivateRecipeResetCm.carry c before (ReachedResidentRecipeWireCm.wire ⟨N, q⟩ ++ rest))
        (PrivateRecipeResetCm.carry c (ReachedSignedFieldLoadCm.initial c.sparse q rows w reply tail) rest)
        (PrivateRecipeResetCm.capacity (PrivateRecipeResetCm.carry c before (ReachedResidentRecipeWireCm.wire ⟨N, q⟩ ++ rest)) +
          1 + 1 + tailCost) ∧
      tailCost ≤ 130 * PrivateRecipeResetStepsCm.readCost ⟨N, q⟩ + 10 * q.field.size + 250 ∧
      ∀ p, PrivateRecipeResetPortsCm.keepInitial p = false →
        (PrivateRecipeResetCm.carry c (ReachedSignedFieldLoadCm.initial c.sparse q rows w reply tail) rest p).length ≤
          tailCost := by
  let request : ReachedResidentRecipeWireCm.Request := ⟨N, q⟩
  let s := cold (ReachedResidentRecipeWireCm.wire request ++ rest) tail
  let d := ResidentRecipeReadCm.ready request rest []
  let readState := {s with descriptor := d}
  let cfg := {readState with cfg := q.config}
  let stem := {cfg with stem := (SignedFieldPacketWriterCm.stem (q.packet rows reply)).reverse}
  let key := {stem with descriptor := PrivateRecipeResetStepsCm.noKey d, reverseId := (TreeIO.tape (num q.field)).reverse}
  let turned := {key with reverseId := [], field := TreeIO.tape (num q.field)}
  let unit := {turned with unit := q.config 3}
  let low := {unit with low := q.config 2}
  have a := cleared c before stable (ReachedResidentRecipeWireCm.wire request ++ rest)
  rw [packets] at a
  have blankDescriptor : s.descriptor = ResidentRecipeReadCm.start request rest [] := by
    funext i; rcases i with i|_
    · cases i <;> rfl
    · rfl
  have b := PrivateRecipeResetStepsCm.read_exec c s request rest blankDescriptor
  have c' := PrivateRecipeResetStepsCm.replay_exec c readState request rest rfl (fun _ => rfl)
  have d' := PrivateRecipeResetStepsCm.stem_exec c cfg request rest rows reply rfl ⟨rfl, rfl⟩
  have e := PrivateRecipeResetStepsCm.key_exec c stem request rest rfl rfl
  have f := PrivateRecipeResetStepsCm.key_turned c key q.field rfl rfl
  have g := PrivateRecipeResetStepsCm.unit_exec c turned rfl
  have h := PrivateRecipeResetStepsCm.low_exec c unit rfl
  have hReadMounted := ResidentRecipeReadCm.mounted request rest []
  have hNonKeepLen : ∀ i : ResidentRecipeReadCm.Tape, PrivateRecipeResetStepsCm.keepJobs i = false →
      (d i).length ≤ PrivateRecipeResetStepsCm.readCost request := by
    intro i hi
    have hLen := hReadMounted.length i
    have hStart0 : ResidentRecipeReadCm.start request rest [] i = [] := by
      rcases i with r|sl
      · cases r <;> first | rfl | (simp [PrivateRecipeResetStepsCm.keepJobs] at hi)
      · rfl
    rw [hStart0, List.length_nil, Nat.zero_add] at hLen
    exact hLen
  have hCfgPortOff : ∀ sl : BitTape.Order.Lift.Slot,
      PrivateRecipeResetStepsCm.keepJobs (ResidentRecipeReadCm.configPort sl) = false := by
    intro sl; unfold ResidentRecipeReadCm.configPort
    split_ifs <;> rfl
  have hCfgSrcLen : ∀ sl : BitTape.Order.Lift.Slot,
      (ResidentRecipeReadCm.configSource sl readState.descriptor).length ≤
        PrivateRecipeResetStepsCm.readCost request := by
    intro sl; exact hNonKeepLen _ (hCfgPortOff sl)
  have hNoKeyCap : ∀ i, PrivateRecipeResetStepsCm.keepJobs i = false →
      (low.descriptor i).length ≤ PrivateRecipeResetStepsCm.readCost request := by
    intro i hi
    simp only [low, unit, turned, key, PrivateRecipeResetStepsCm.noKey]
    split_ifs
    · simp
    · exact hNonKeepLen i hi
  have clean := PrivateRecipeResetStepsCm.cleaned c low
    (PrivateRecipeResetStepsCm.readCost request) hNoKeyCap
  have unread : low.descriptor (.inl .src) = rest := by
    change PrivateRecipeResetStepsCm.noKey d (.inl .src) = rest
    rw [PrivateRecipeResetStepsCm.noKey,
      ite_eq_right (show (Sum.inl PreHit.Main.Loader.Reg.src : ResidentRecipeReadCm.Tape) ≠ .inl .key by nofun)]
    rfl
  rw [reset_descriptor low.descriptor rest unread] at clean
  have finish := armed c {low with descriptor := PrivateRecipeResetCm.onlyJobs rest}
  change arm.Exec (PrivateRecipeResetPortsCm.store c {low with descriptor := PrivateRecipeResetCm.onlyJobs rest})
    (PrivateRecipeResetPortsCm.store c (readyScratch q rows reply rest tail)) 1 at finish
  rw [matched c q rows w reply rest tail sealed] at finish
  have hTailRun := (((((((b.seq c').seq d').seq e).seq f).seq g).seq h).seq clean).seq finish
  let tailCost :=
    PrivateRecipeResetStepsCm.readCost request + 1 + PrivateRecipeResetStepsCm.replayCost readState + 1 +
      ResidentRecipeStemCm.price cfg.descriptor + 1 +
      ResidentRecipeKeyCm.work (BitXHeap.encode request.r.field.size request.r.field) + 1 +
      ((TreeIO.tape (num q.field)).length + 1) + 1 +
      (3 * (turned.cfg 3).length + 4) + 1 +
      (3 * (unit.cfg 2).length + 4) + 1 +
      (PrivateRecipeResetStepsCm.readCost request + 1) + 1 + 1
  have hFullRun : PrivateRecipeResetCm.block.Exec
      (PrivateRecipeResetCm.carry c before (ReachedResidentRecipeWireCm.wire request ++ rest))
      (PrivateRecipeResetCm.carry c (ReachedSignedFieldLoadCm.initial c.sparse q rows w reply tail) rest)
      (PrivateRecipeResetCm.capacity (PrivateRecipeResetCm.carry c before (ReachedResidentRecipeWireCm.wire request ++ rest)) +
        1 + 1 + tailCost) := by
    have hAssoc : PrivateRecipeResetCm.block.Exec
        (PrivateRecipeResetCm.carry c before (ReachedResidentRecipeWireCm.wire request ++ rest))
        (PrivateRecipeResetCm.carry c (ReachedSignedFieldLoadCm.initial c.sparse q rows w reply tail) rest) _ :=
      ((((((((a.seq b).seq c').seq d').seq e).seq f).seq g).seq h).seq clean).seq finish
    exact hAssoc.mono (by dsimp only [tailCost]; omega)
  have hReplayLe : PrivateRecipeResetStepsCm.replayCost readState ≤
      (3 * PrivateRecipeResetStepsCm.readCost request + 5) * 32 + 1 := by
    have h1 := fieldConfigReplay_price_le (fun i => ResidentRecipeReadCm.configSource i readState.descriptor)
      (List.finRange 32) (PrivateRecipeResetStepsCm.readCost request) (fun i _ => hCfgSrcLen i)
    simpa only [PrivateRecipeResetStepsCm.replayCost, List.length_finRange] using h1
  have hStemLe : ResidentRecipeStemCm.price readState.descriptor ≤
      20 * PrivateRecipeResetStepsCm.readCost request + 39 := by
    have h3 := hCfgSrcLen 3; have h0 := hCfgSrcLen 0
    have h1 := hCfgSrcLen 1; have h2 := hCfgSrcLen 2
    simp only [ResidentRecipeStemCm.price, ResidentRecipeStemCm.fee]; omega
  have hKeyLe : ResidentRecipeKeyCm.work (BitXHeap.encode q.field.size q.field) ≤ 5 * q.field.size + 1 := by
    have h1 := recipeKeyWork_le (BitXHeap.encode q.field.size q.field)
    rwa [BitXHeap.encode_length] at h1
  have hFieldW : (TreeIO.tape (num q.field)).length ≤ 4 * q.field.size + 1 := by
    rw [TreeIO.tape_len]
    have hBits : ∀ bs : List Bool, TreeIO.width (T.bits bs) ≤ 4 * bs.length + 1 := by
      intro bs
      induction bs with
      | nil => decide
      | cons b bs ih =>
        have hCons : T.bits (b :: bs) = T.pair (T.bit b) (T.bits bs) := rfl
        rw [hCons, TreeIO.pair_width]
        cases b
        · simp only [T.bit, TreeIO.nil_width, List.length_cons, Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [T.bit, TreeIO.pair_width, TreeIO.nil_width, List.length_cons, ↓reduceIte]
          omega
    have h1 := hBits (BitXHeap.encode q.field.size q.field)
    rw [BitXHeap.encode_length] at h1
    exact h1
  have hCfgEq : ∀ sl : BitTape.Order.Lift.Slot,
      q.config sl = ResidentRecipeReadCm.configSource sl readState.descriptor := fun sl =>
    (ResidentRecipeReadCm.configuration request rest [] sl).symm
  have hU3 : (q.config 3).length ≤ PrivateRecipeResetStepsCm.readCost request := by
    rw [hCfgEq 3]; exact hCfgSrcLen 3
  have hU2 : (q.config 2).length ≤ PrivateRecipeResetStepsCm.readCost request := by
    rw [hCfgEq 2]; exact hCfgSrcLen 2
  have hColdZero : ∀ p, PrivateRecipeResetPortsCm.keepInitial p = false →
      PrivateRecipeResetPortsCm.store c s p = [] := by
    intro p hp
    have hEq := swept c before stable (ReachedResidentRecipeWireCm.wire request ++ rest)
    rw [packets] at hEq
    have hAt := congrFun hEq p
    simp only [Sweep.retain, hp, Bool.false_eq_true, ↓reduceIte] at hAt
    exact hAt.symm
  refine ⟨_, hFullRun, ?_, ?_⟩
  · dsimp only [tailCost, turned, unit, key, stem, cfg, readState, request] at *
    omega
  · intro p hp
    have hLen := hTailRun.length p
    rw [hColdZero p hp, List.length_nil, Nat.zero_add] at hLen
    exact hLen

theorem installed_capacity_zero (c : PrivateRecipeResetPortsCm.Context) (tail jobs : List Cell) :
    PrivateRecipeResetCm.capacity (PrivateRecipeResetCm.carry c (PrivateRecipeQueueBootCm.installed c tail) jobs) = 0 := by
  unfold PrivateRecipeResetCm.capacity PrivateRecipeResetCm.capacityFor
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun p _ => ?_
  cases hkp : PrivateRecipeResetPortsCm.keepInitial p with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hZero : PrivateRecipeResetCm.carry c (PrivateRecipeQueueBootCm.installed c tail) jobs p = [] := by
      rcases p with (live | q) | u
      · simp [PrivateRecipeResetPortsCm.keepInitial] at hkp
      · change PrivateRecipeQueueBootCm.installed c tail q = []
        rcases q with (q1 | b) | (sp | f)
        · simp [PrivateRecipeQueueBootCm.installed, PrivateRecipeQueueBootCm.blank, ReachedSignedFieldLoadCm.packetAt]
        · cases b
          · simp [PrivateRecipeResetPortsCm.keepInitial] at hkp
          · simp [PrivateRecipeQueueBootCm.installed, PrivateRecipeQueueBootCm.blank, ReachedSignedFieldLoadCm.packetAt]
        · simp [PrivateRecipeResetPortsCm.keepInitial] at hkp
        · have hne : (.inr (.inr f) : PrivateMixedSignedHandoffCm.Loader) ≠ ReachedSignedFieldLoadCm.packetAt := by
            intro hEq
            rw [hEq] at hkp
            simp [PrivateRecipeResetPortsCm.keepInitial, ReachedSignedFieldLoadCm.packetAt,
              SelectedSignedFieldPacketCm.packetAt] at hkp
          simp [PrivateRecipeQueueBootCm.installed, PrivateRecipeQueueBootCm.blank, hne]
      · simp [PrivateRecipeResetPortsCm.keepInitial] at hkp
    simp [hZero]

theorem recipeQueue_exec_bounded {N : ℕ} (c : PrivateRecipeResetPortsCm.Context)
    (rs : List (SelectedSignedFieldPacketCm.Recipe N)) (rows : List SignedRow)
    (A w : ℕ) (reply : Pick.Answer) (old : Store PrivateMixedSignedHandoffCm.Loader Cell)
    (tail : List Cell) (initCap resetCap : ℕ)
    (stable : PrivateRecipeResetCm.Stable c old)
    (packets : old ReachedSignedFieldLoadCm.packetAt = tail)
    (signed : c.prod PrivateMixedLedgersCm.signedPort = (PostPeelSignedArchiveCm.stream rows).reverse)
    (sealed : c.archive = (PostPeelSignedArchiveCm.stream rows).reverse)
    (answer : PrivateMixedSparsePortCm.state c.prod c.sparse [] [.bit true] PrivateMixedSparsePortCm.answerPort =
      Validate.binary w reply)
    (status : PrivateMixedSparsePortCm.state c.prod c.sparse [] [.bit true] PrivateMixedSparsePortCm.statusPort =
      [.bit reply.isSome])
    (hInitCap : PrivateRecipeResetCm.capacity (PrivateRecipeResetCm.carry c old (ReachedPrivateRecoveryQueueCm.jobs rs)) ≤ initCap)
    (hReset : ∀ q ∈ rs, 130 * PrivateRecipeResetStepsCm.readCost ⟨N, q⟩ + 10 * q.field.size + 250 ≤ resetCap) :
    ∃ (done : Store PrivateMixedSignedHandoffCm.Loader Cell) (paid : ℕ),
      ReachedPrivateRecoveryQueueCm.block.Exec (PrivateRecipeResetCm.carry c old (ReachedPrivateRecoveryQueueCm.jobs rs))
        (PrivateRecipeResetCm.carry c done []) paid ∧
      paid ≤ initCap + rs.length * (2 * resetCap + 6) +
        2 * (rs.map fun q => ReachedSignedFieldLoadCm.price c.sparse q rows + 1 +
          SelectedSignedFieldPacketCm.price q rows A w reply).sum + 1 ∧
      PrivateRecipeResetCm.carry c done [] PrivateMixedRecoveryQueueCm.packetsAt =
        MultiFieldFoldCm.stream (PrivateMixedRecoveryQueueCm.packets rs rows reply) ++ tail ∧
      PrivateRecipeResetCm.carry c done [] PrivateMixedRecoveryQueueCm.archiveAt =
        (PostPeelSignedArchiveCm.stream rows).reverse := by
  let jobCost (q : SelectedSignedFieldPacketCm.Recipe N) : ℕ :=
    ReachedSignedFieldLoadCm.price c.sparse q rows + 1 +
      SelectedSignedFieldPacketCm.price q rows A w reply
  have hTrace : ∀ (todo : List (SelectedSignedFieldPacketCm.Recipe N))
      (cur : Store PrivateMixedSignedHandoffCm.Loader Cell) (curTail : List Cell) (curCap : ℕ),
      PrivateRecipeResetCm.Stable c cur →
      cur ReachedSignedFieldLoadCm.packetAt = curTail →
      PrivateRecipeResetCm.capacity (PrivateRecipeResetCm.carry c cur (ReachedPrivateRecoveryQueueCm.jobs todo)) ≤ curCap →
      (∀ q ∈ todo, 130 * PrivateRecipeResetStepsCm.readCost ⟨N, q⟩ + 10 * q.field.size + 250 ≤ resetCap) →
      ∃ (done : Store PrivateMixedSignedHandoffCm.Loader Cell) (paid : ℕ),
        PrivateMixedRecoveryQueueCm.Trace PrivateRecipeResetCm.block c.prod c.sparse rows A w reply todo
          (PrivateRecipeResetCm.carry c cur (ReachedPrivateRecoveryQueueCm.jobs todo))
          (PrivateRecipeResetCm.carry c done []) curTail paid ∧
        paid ≤ curCap + todo.length * (2 * resetCap + 6) + 2 * (todo.map jobCost).sum + 1 := by
    intro todo
    induction todo with
    | nil =>
      intro cur curTail curCap _ hPkt _ _
      exact ⟨cur, 1, .done rfl hPkt signed, by simp⟩
    | cons job rest ih =>
      intro cur curTail curCap hSt hPkt hCap hRes
      obtain ⟨tailCost, hLoaded, hTailLe, hInitNonKeep⟩ :=
        reset_exec_bounded c cur hSt job rows w reply (ReachedPrivateRecoveryQueueCm.jobs rest) curTail sealed hPkt
      obtain ⟨out, hRan, hNewTail, hSame⟩ :=
        field c job rows A w reply curTail signed sealed answer status
      have hNextCap : PrivateRecipeResetCm.capacity
          (PrivateRecipeResetCm.carry c out (ReachedPrivateRecoveryQueueCm.jobs rest)) ≤
          resetCap + jobCost job := by
        unfold PrivateRecipeResetCm.capacity PrivateRecipeResetCm.capacityFor
        refine Finset.sup_le fun p _ => ?_
        cases hkp : PrivateRecipeResetPortsCm.keepInitial p with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases p with pField | u
          · have hLen := hRan.length pField
            have hInLen := hInitNonKeep (.inl pField) hkp
            have hTailC : tailCost ≤ resetCap := hTailLe.trans (hRes job List.mem_cons_self)
            change (PrivateMixedSignedHandoffCm.bank c.prod c.sparse out pField).length ≤ _
            change (PrivateMixedSignedHandoffCm.bank c.prod c.sparse
              (ReachedSignedFieldLoadCm.initial c.sparse job rows w reply curTail) pField).length ≤ tailCost at hInLen
            dsimp only [jobCost]
            omega
          · cases u; simp [PrivateRecipeResetPortsCm.keepInitial] at hkp
      obtain ⟨done, later, hRestTr, hLaterLe⟩ := ih out ((job.packet rows reply).entry ++ curTail)
        (resetCap + jobCost job) hSame hNewTail hNextCap
        (fun q hq => hRes q (List.mem_cons_of_mem _ hq))
      have hActive : PrivateRecipeResetCm.carry c cur (ReachedPrivateRecoveryQueueCm.jobs (job :: rest))
          PrivateMixedRecoveryQueueCm.jobsAt ≠ [] := by
        change ReachedResidentRecipeWireCm.wire ⟨N, job⟩ ++ ReachedPrivateRecoveryQueueCm.jobs rest ≠ []
        simp [ReachedResidentRecipeWireCm.wire, BitTape.Order.Params.piece]
      have hResJ : tailCost ≤ resetCap := hTailLe.trans (hRes job List.mem_cons_self)
      have hCap' : PrivateRecipeResetCm.capacity
          (PrivateRecipeResetCm.carry c cur (ReachedResidentRecipeWireCm.wire ⟨N, job⟩ ++ ReachedPrivateRecoveryQueueCm.jobs rest)) ≤
          curCap := hCap
      refine ⟨done, _, .next hActive hLoaded hRan hNewTail hRestTr, ?_⟩
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, one_mul] at hLaterLe ⊢
      dsimp only [jobCost] at hLaterLe ⊢
      omega
  obtain ⟨done, paid, hTr, hPaidLe⟩ := hTrace rs old tail initCap stable packets hInitCap hReset
  obtain ⟨hExec, hPkts, hArc⟩ := PrivateMixedRecoveryQueueCm.reached hTr
  exact ⟨done, paid, hExec, hPaidLe, hPkts, hArc⟩

theorem crtOutcomeClose_failed_bounded (N : ℕ) (c : ReachedRecoverStageCm.Scratch)
    (src : Store (Fin 3) Cell) :
    ∃ out spent, ReachedCRTOutcomeCloseCm.block.Exec
        (ReachedCRTOutcomeCloseCm.start c src (.failed : MainInternalChildLoop.Outcome N (ZMod N))) out spent ∧
      spent ≤ c.index.length + c.limit.length + c.clock.length + 20 ∧
      ∀ i, out (ReachedCRTOutcomeCloseCm.publicPort i) = Compact.output N none i := by
  let fieldS := ReachedCRTProductCloseCm.field N [] [] []
  let place (p : Store Compact.Stack Cell) :=
    ReachedCRTOutcomeCloseCm.bank (ReachedCRTProductCloseCm.bank p fieldS src) (Compact.bin 0)
  let marked := place (publicBank (N := N) c [] [.bit false])
  let out := place (Compact.output N none)
  have stamped : (addFlag false).Exec
      (ReachedCRTOutcomeCloseCm.start c src (.failed : MainInternalChildLoop.Outcome N (ZMod N))) marked 1 := by
    apply Order.Control.exec
    rintro (((p|_)|_)|_)
    · cases p <;> rfl
    · rfl
    · rfl
    · rfl
  have cleaned := publicLink.subrun (cleanup_exec N c.index c.limit c.clock none) (m := marked) (s := out)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (((p|_)|_)|_) h
      · change publicLink.fromSlot (ReachedCRTOutcomeCloseCm.publicPort p) = none at h
        rw [publicLink.forward p (ReachedCRTOutcomeCloseCm.publicPort p) rfl] at h
        cases h
      · rfl
      · rfl
      · rfl)
  have noFactor : divisor (peek (ReachedCRTOutcomeCloseCm.start c src (.failed : MainInternalChildLoop.Outcome N (ZMod N)))) = false := by
    simp only [divisor, peek, ReachedCRTOutcomeCloseCm.start, ReachedCRTOutcomeCloseCm.bank,
      ReachedCRTOutcomeCloseCm.tagAt, Sum.elim_inr, ReachedRationalPortCm.tagNumber]; decide
  have nonRow : root (peek (ReachedCRTOutcomeCloseCm.start c src (.failed : MainInternalChildLoop.Outcome N (ZMod N)))) = false := by
    simp only [root, peek, ReachedCRTOutcomeCloseCm.start, ReachedCRTOutcomeCloseCm.bank,
      ReachedCRTOutcomeCloseCm.tagAt, Sum.elim_inr, ReachedRationalPortCm.tagNumber]; decide
  exact ⟨out, _, Rational.Branch.choose_no (cond := root) nonRow
    (Rational.Branch.choose_no (cond := divisor) noFactor (stamped.seq cleaned)), by omega, fun _ => rfl⟩

theorem crtOutcomeClose_early_bounded {N d : ℕ} (safe : BitXHeap.Safe N d)
    (c : ReachedRecoverStageCm.Scratch) (src : Store (Fin 3) Cell)
    (value : src 1 = Pick.Scalar.num N.size d) :
    ∃ out spent, ReachedCRTOutcomeCloseCm.block.Exec (ReachedCRTOutcomeCloseCm.start c src (.factor d safe)) out spent ∧
      spent ≤ 3 * N.size + c.index.length + c.limit.length + c.clock.length + 30 ∧
      ∀ i, out (ReachedCRTOutcomeCloseCm.publicPort i) = Compact.output N (some d) i := by
  let tag := Compact.bin (ReachedRationalPortCm.tagNumber (.factor d safe : MainInternalChildLoop.Outcome N (ZMod N)))
  let fieldS := ReachedCRTProductCloseCm.field N [] [] []
  let place (p : Store Compact.Stack Cell) :=
    ReachedCRTOutcomeCloseCm.bank (ReachedCRTProductCloseCm.bank p fieldS src) tag
  let a := place (publicBank (N := N) c (Pick.Scalar.num N.size d) [])
  let b := place (publicBank (N := N) c (Pick.Scalar.num N.size d) [.bit true])
  let res := place (Compact.output N (some d))
  have copied : copy.Exec (ReachedCRTOutcomeCloseCm.start c src (.factor d safe)) a
      (3 * (Pick.Scalar.num N.size d).length + 4) := by
    unfold copy
    exact @Block.copy_exec _ (Classical.decEq _) _ _ _ _ _ _ value rfl rfl (by
      rintro (((p|_)|_)|_) h
      · cases p <;> first | rfl | exact (h rfl).elim
      · rfl
      · rfl
      · rfl)
  have marked : (addFlag true).Exec a b 1 := by
    apply Order.Control.exec
    rintro (((p|_)|_)|_)
    · cases p <;> rfl
    · rfl
    · rfl
    · rfl
  have cleared : clear.Exec b res (c.index.length + c.limit.length + c.clock.length + 8) := by
    have canonical := cleanup_exec N c.index c.limit c.clock (some d)
    rw [← CompactFactorReturnCm.payload_eq] at canonical
    exact publicLink.subrun canonical (m := b) (s := res) (fun _ => rfl) (fun _ => rfl) (by
      rintro (((p|_)|_)|_) h
      · change publicLink.fromSlot (ReachedCRTOutcomeCloseCm.publicPort p) = none at h
        rw [publicLink.forward p (ReachedCRTOutcomeCloseCm.publicPort p) rfl] at h
        cases h
      · rfl
      · rfl
      · rfl)
  have factorTag : divisor (peek (ReachedCRTOutcomeCloseCm.start c src (.factor d safe))) = true := by
    simp only [divisor, peek, ReachedCRTOutcomeCloseCm.start, ReachedCRTOutcomeCloseCm.bank,
      ReachedCRTOutcomeCloseCm.tagAt, Sum.elim_inr, ReachedRationalPortCm.tagNumber]; decide
  have nonRow : root (peek (ReachedCRTOutcomeCloseCm.start c src (.factor d safe))) = false := by
    simp only [root, peek, ReachedCRTOutcomeCloseCm.start, ReachedCRTOutcomeCloseCm.bank,
      ReachedCRTOutcomeCloseCm.tagAt, Sum.elim_inr, ReachedRationalPortCm.tagNumber]; decide
  have hEarlyExec : early.Exec (ReachedCRTOutcomeCloseCm.start c src (.factor d safe)) res _ :=
    (copied.seq marked).seq cleared
  have branch := Rational.Branch.choose_yes (D := failed) (cond := divisor) factorTag hEarlyExec
  have hNumLen : (Pick.Scalar.num N.size d).length = N.size := BitTape.Mod.Update.num_length N.size d
  refine ⟨res, _, Rational.Branch.choose_no (cond := root) nonRow branch, ?_, fun _ => rfl⟩
  rw [hNumLen]; omega

theorem crtOutcomeClose_row_bounded {N : ℕ} [NeZero N] (A : ℕ)
    (ps : List (MultiFieldFoldCm.Packet N)) (privateRoot publicRoot : ZMod N) (big : 1 < N)
    (c : ReachedRecoverStageCm.Scratch) (src : Store (Fin 3) Cell)
    (packets : src 0 = MultiFieldFoldCm.stream ps)
    (rationalTape : src 1 = Pick.Scalar.num N.size publicRoot.val)
    (privateTape : src 2 = Pick.Scalar.num N.size privateRoot.val) :
    let y := MultiFieldFoldCm.outcome A ps publicRoot
    let answer := MultiFieldFactorCm.result A privateRoot y
    ∃ out spent, ReachedCRTOutcomeCloseCm.block.Exec (ReachedCRTOutcomeCloseCm.start c src (.row publicRoot)) out spent ∧
      spent ≤ 3 * (MultiFieldFoldCm.stream ps).length + MultiFieldFoldCm.bill A ps +
        512 * (N.size + 1) ^ 3 + 15 * N.size + c.index.length + c.limit.length + c.clock.length + 80 ∧
      (∀ i, out (ReachedCRTOutcomeCloseCm.publicPort i) = Compact.output N answer i) ∧
      ∀ d, answer = some d → BitXHeap.Safe N d := by
  intro y answer
  let original := ReachedRecoverStageCm.initial N c
  have prep := ReachedCRTProductCloseCm.mounted N c src
  rw [packets, rationalTape, privateTape] at prep
  obtain ⟨carry, fold⟩ := MultiFieldFactorCm.exec A ps privateRoot publicRoot big
  have paid := useField.subrun fold
    (m := ReachedCRTProductCloseCm.bank original
      (ReachedCRTProductCloseCm.field N (MultiFieldFoldCm.stream ps)
        (Pick.Scalar.num N.size publicRoot.val) (Pick.Scalar.num N.size privateRoot.val)) src)
    (s := ReachedCRTProductCloseCm.bank original (MultiFieldFactorCm.output A privateRoot carry y) src)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_|f)|_) h
      · rfl
      · rw [useField.forward f (.inl (.inr f)) rfl] at h; cases h
      · rfl)
  let f := MultiFieldFactorCm.output A privateRoot carry y
  have payload : f MultiFieldFactorCm.factorSlot = Arena.payload N.size answer :=
    CompactFactorReturnCm.payload_eq N.size answer
  have returned := CompactFactorReturnCm.of_output N c.index c.limit c.clock answer f payload rfl
  let prodOut := ReachedCRTProductCloseCm.bank (Compact.output N answer) (CompactFactorReturnCm.drained f) src
  have move := useReturn.subrun returned (m := ReachedCRTProductCloseCm.bank original f src) (s := prodOut)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i|_) h
      · rw [useReturn.forward i (.inl i) rfl] at h; cases h
      · rfl)
  let out := ReachedCRTOutcomeCloseCm.bank prodOut (Compact.bin 1)
  have used := product.subrun ((prep.seq paid).seq move)
    (m := ReachedCRTOutcomeCloseCm.start c src (.row publicRoot)) (s := out)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i|_) h
      · rw [product.forward i (.inl i) rfl] at h; cases h
      · rfl)
  have rowTagTrue : root (peek (ReachedCRTOutcomeCloseCm.start c src (.row publicRoot))) = true := by
    simp only [root, peek, ReachedCRTOutcomeCloseCm.start, ReachedCRTOutcomeCloseCm.bank,
      ReachedCRTOutcomeCloseCm.tagAt, Sum.elim_inr, ReachedRationalPortCm.tagNumber]; decide
  have hFinLe : MultiFieldFactorCm.finishCost privateRoot (MultiFieldFoldCm.outcome A ps publicRoot) ≤
      512 * (N.size + 1) ^ 3 + 4 * N.size + 13 := by
    have hNonneg : 0 ≤ 512 * (N.size + 1) ^ 3 := Nat.zero_le _
    cases MultiFieldFoldCm.outcome A ps publicRoot with
    | row b =>
      have hb := BitTape.PreHit.Main.Joined.bound privateRoot b
      unfold BitTape.PreHit.Main.Joined.limit at hb
      simp only [MultiFieldFactorCm.finishCost]
      omega
    | factor _ _ => simp only [MultiFieldFactorCm.finishCost]; omega
    | failed => simp only [MultiFieldFactorCm.finishCost]; omega
  have hPayLen : (Arena.payload N.size answer).length ≤ N.size := by
    cases answer <;> simp [Arena.payload]
  have hCopyLe : ReachedCRTProductCloseCm.copying src ≤ 3 * (MultiFieldFoldCm.stream ps).length + 6 * N.size + 14 := by
    unfold ReachedCRTProductCloseCm.copying
    rw [packets, rationalTape, privateTape, BitTape.Mod.Update.num_length, BitTape.Mod.Update.num_length]
    omega
  refine ⟨out, _, Rational.Branch.choose_yes (cond := root) rowTagTrue used, ?_, fun _ => rfl,
    fun d proof => MultiFieldFactorCm.safe A privateRoot y d proof⟩
  unfold CompactFactorReturnCm.price
  omega

end Wave3GConcreteGoldenDriverWorkCm

#print axioms Wave3GConcreteGoldenDriverWorkCm.drawBlock_exec_length
#print axioms Wave3GConcreteGoldenDriverWorkCm.sparseAnswer_length_le
#print axioms Wave3GConcreteGoldenDriverWorkCm.recipeQueue_exec_bounded
