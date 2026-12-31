/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ResidentRecipeQueueCm
public import BitTapeModMount
import all BitTapeModMount

public section

/-! A single resident-recipe queue reads every input size and every family
from its resident context in two streaming `Walk.block` passes:
1. Pass 1 extracts each field's explicit `ReachedResidentRecipeWireCm.input`
   using a direct `Call` (zero opaque `Fast`/`BitYSeed.exp` on the resident
   context `M_ctx`), costing `O(count * M_ctx^3)` (`Rate (4 * η)` for `Rate η`
   context width and slot count).
2. Pass 2 serializes each field descriptor using `ReachedResidentRecipeWireCm.emitter`
   with empty context `.nil` (while stashing `.ctx` in a `Mount.hide` scratch
   tape), so the opaque `BitYSeed.exp` only acts on `Rate 0` per-item bounds
   `M_item`, costing `Rate η`. -/
noncomputable section
namespace ResidentRecipeLiteralQueueCm

open BitTape BitTape.Packing BitTape.Packing.Walk BitTape.Mod
open BitXCode BitYCost BitYFeasible BitYBackend
open NativeMixedLedger (Family)
open ResidentRecipeQueueCm (Source message context request wire weight)
open Filter

set_option maxRecDepth 35000
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 100000
set_option compiler.extract_closed false

structure Sample where
  N : ℕ
  k : ℕ
  F : Family N k
  resident : T
  pos : 1 < N
  source : Source N k F resident

/-! ### Part 1. Explicit linear tree-to-`Walk.cells` segment serializer -/

private theorem width_bits (bs : List Bool) :
    TreeIO.width (T.bits bs) ≤ 4 * bs.length + 1 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb : TreeIO.width (T.bit b) ≤ 3 := by cases b <;> decide
    simp only [T.bits, List.foldr_cons, TreeIO.pair_width, List.length_cons]
    change TreeIO.width (T.bit b) + TreeIO.width (T.bits bs) + 1 ≤ _
    omega

private theorem width_num (n : ℕ) : TreeIO.width (num n) ≤ 4 * n.size + 1 := by
  simpa only [num, BitXHeap.encode_length] using width_bits (BitXHeap.encode n.size n)

private theorem width_integer (z : ℤ) : TreeIO.width (integer z) ≤ 4 * z.natAbs.size + 5 := by
  cases z with
  | ofNat n =>
    have h := width_num n
    have hb : TreeIO.width (T.bit false) ≤ 3 := by decide
    simp only [integer, TreeIO.pair_width]
    change TreeIO.width (T.bit false) + TreeIO.width (num n) + 1 ≤ 4 * n.size + 5
    omega
  | negSucc n =>
    have h := width_num n
    have hsz : n.size ≤ (n + 1).size := Nat.size_le_size (Nat.le_succ n)
    have hb : TreeIO.width (T.bit true) ≤ 3 := by decide
    simp only [integer, Int.natAbs_negSucc, Nat.succ_eq_add_one, TreeIO.pair_width]
    omega

private theorem width_wordTree (w : LiteralPublicOrder.Word) :
    TreeIO.width (BitYReconstruct.wordTree w) ≤ 6 * w.length + 4 * (w.map (·.natAbs.size)).sum + 1 := by
  induction w with
  | nil => decide
  | cons z zs ih =>
    have hz := width_integer z
    simp only [BitYReconstruct.wordTree, BitYReconstruct.listTree, List.foldr_cons,
      TreeIO.pair_width, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem width_wireInput (q : ReachedResidentRecipeWireCm.Request) :
    TreeIO.width (ReachedResidentRecipeWireCm.input q) ≤ 10 * ReachedResidentRecipeWireCm.weight q + 30 := by
  have hN := width_num q.N
  have hF := width_num q.r.field
  have hM := width_wordTree q.r.modulus
  have hL := width_integer q.r.ownLeading
  have hR := width_num q.r.root.val
  simp only [ReachedResidentRecipeWireCm.input, ReachedResidentRecipeWireCm.weight,
    TreeIO.pair_width]
  omega

private theorem writes_cells (x : T) (tail : List Cell) (e : T) :
    Within TreeIO.write (TreeIO.frame TreeIO.write (.pair x (cells tail)) e)
      (cells (TreeIO.tape x ++ tail)) (40 * TreeIO.width x) := by
  induction x generalizing tail with
  | nil =>
    have a : Within (.fst .arg) (TreeIO.frame TreeIO.write (.pair .nil (cells tail)) e) .nil 3 :=
      Within.arg.left
    exact (Within.no a (Within.mk Within.literal Within.arg.right)).mono (by rw [TreeIO.nil_width]; decide)
  | pair x y ix iy =>
    let s := TreeIO.frame TreeIO.write (.pair (.pair x y) (cells tail)) e
    have a : Within (.fst .arg) s (.pair x y) 3 := Within.arg.left
    have h := Within.app Within.self (Within.mk a.right Within.arg.right) (iy tail)
    have b := Within.app (Within.self (x := T.pair (.pair x y) (cells tail)) (f := T.pair TreeIO.write e))
      (Within.mk a.left h) (ix (TreeIO.tape y ++ tail))
    have hEq : T.pair (.bit false) (cells (TreeIO.tape x ++ (TreeIO.tape y ++ tail))) =
        cells (TreeIO.tape (.pair x y) ++ tail) := by
      simp [TreeIO.tape, TreeIO.word, bits, cells, glyph, List.append_assoc]
    rw [← hEq, TreeIO.pair_width]
    exact (Within.yes a (Within.mk Within.literal b)).mono (by omega)

/-! ### Part 2. Pass 1: Explicit `Call` extracting `ReachedResidentRecipeWireCm.input` segments -/

private def payload : T :=
  let ctx := T.arg.snd
  let input := ctx.fst.mk (ctx.snd.mk T.arg.fst)
  ctx.fst.mk ((T.app (.literal ResidentFieldRecipeCm.program) input).fst)

private def step1Body : T :=
  let seg := T.app (.literal (.pair TreeIO.write .nil)) (.mk payload (.literal (cells [.last])))
  (seg.mk T.arg.snd).mk (.literal (.bit false))

private def step1Code : T := .pair step1Body .nil

private theorem step1_call {N k : ℕ} {F : Family N k} {resident : T}
    (pos : 1 < N) (s : Source N k F resident) :
    Call step1Code (.pair (message s) (context N resident))
      (.pair (.pair (cells (segment (ReachedResidentRecipeWireCm.input (request s))))
        (context N resident)) (.bit false))
      (ResidentFieldRecipeCm.visits F s.id s.width +
        40 * TreeIO.width (ReachedResidentRecipeWireCm.input (request s)) + 60) := by
  apply Call.body
  let ρ := TreeIO.frame step1Body (.pair (message s) (context N resident)) .nil
  have arg : Within T.arg ρ (.pair (message s) (context N resident)) 2 := .arg
  have inp := arg.right.left.mk (arg.right.right.mk arg.left)
  have read := (ResidentFieldRecipeCm.counted pos s.read).run Within.literal inp
  have wireIn : Within payload ρ (ReachedResidentRecipeWireCm.input (request s))
      (ResidentFieldRecipeCm.visits F s.id s.width + 30) := by
    have h0 := arg.right.left.mk read.left
    have hSh := ReachedResidentRecipeWireCm.shaped F s.id (by omega)
    change Within payload ρ (.pair (num N) (ResidentFieldRecipeCm.output F s.id)) _ at h0
    rw [← hSh] at h0
    exact h0.mono (by omega)
  have ser := Within.app (Within.literal (ρ := ρ) (y := .pair TreeIO.write .nil))
    (wireIn.mk Within.literal)
    (writes_cells (ReachedResidentRecipeWireCm.input (request s)) [.last] .nil)
  have hSeg : TreeIO.tape (ReachedResidentRecipeWireCm.input (request s)) ++ [.last] =
      segment (ReachedResidentRecipeWireCm.input (request s)) := rfl
  rw [hSeg] at ser
  exact ((ser.mk arg.right).mk Within.literal).mono (by omega)

/-! ### Part 3. Pass 2: Context-free `ReachedResidentRecipeWireCm.emitter` walk via `Mount.hide` -/

private abbrev HidePort := Walk.Port ⊕ Unit

private def hideWalkLink : Link Walk.Port HidePort where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr () => none
  forward := by intro _ _ h; cases h; rfl
  backward := by rintro (_|_) _ h <;> cases h; rfl

private def pushNilRule (_ : View HidePort Cell) : HidePort → Cmd Cell
  | .inl .ctx => .push (.bit true)
  | _ => .stay

private def pass2Inner : Block HidePort :=
  ((((Block.move (.inl .ctx : HidePort) (.inr ()) (by nofun)).seq
      (Order.Control.one pushNilRule)).seq
    (hideWalkLink.subcall (Walk.block ReachedResidentRecipeWireCm.emitter.code))).seq
    (Block.clear (.inl .ctx : HidePort))).seq
    (Block.move (.inr () : HidePort) (.inl .ctx) (by nofun))

private def pass2Block : Block Walk.Port := Mount.hide pass2Inner

private theorem pass2_exec (ctxTree : T) (qs : List ReachedResidentRecipeWireCm.Request)
    (M_item : ℕ)
    (hW : ∀ q ∈ qs, ReachedResidentRecipeWireCm.weight q ≤ M_item)
    (hLen : ∀ q ∈ qs, (ReachedResidentRecipeWireCm.wire q).length ≤ M_item) :
    let m2 := 10 * M_item + 30
    pass2Block.Exec
      (Walk.place (batch ReachedResidentRecipeWireCm.input qs) ctxTree [])
      (Walk.place (qs.flatMap ReachedResidentRecipeWireCm.wire) ctxTree [])
      ((4 * TreeIO.width ctxTree + 7) + 1 + 1 + 1 +
        Walk.price ReachedResidentRecipeWireCm.emitter.code
          (ReachedResidentRecipeWireCm.emitter.fee m2) qs.length + 1 +
        3 + 1 + (4 * TreeIO.width ctxTree + 7)) := by
  intro m2
  have hRounds : Walk.Rounds ReachedResidentRecipeWireCm.emitter.code
      (ReachedResidentRecipeWireCm.emitter.fee m2)
      (batch ReachedResidentRecipeWireCm.input qs) .nil
      (qs.flatMap ReachedResidentRecipeWireCm.wire) .nil qs.length := by
    induction qs with
    | nil => exact .stop _
    | cons q qs' ih =>
      simp only [batch, List.flatMap_cons, List.length_cons]
      have hqW : ReachedResidentRecipeWireCm.weight q ≤ m2 :=
        (hW q List.mem_cons_self).trans (by omega)
      have hqIn : TreeIO.width (ReachedResidentRecipeWireCm.input q) ≤ m2 :=
        (width_wireInput q).trans (by have := hW q List.mem_cons_self; omega)
      have hqNil : TreeIO.width T.nil ≤ m2 := by rw [TreeIO.nil_width]; omega
      have hqOut : (ReachedResidentRecipeWireCm.wire q).length ≤ m2 :=
        (hLen q List.mem_cons_self).trans (by omega)
      have hStep := ReachedResidentRecipeWireCm.emitter.step q hqW hqIn hqNil hqNil hqOut
      exact .step hStep (ih (fun r hr => hW r (List.mem_cons_of_mem _ hr))
        (fun r hr => hLen r (List.mem_cons_of_mem _ hr)))
  apply Mount.hide_exec (P := pass2Inner)
  let src0 := batch ReachedResidentRecipeWireCm.input qs
  let out0 := qs.flatMap ReachedResidentRecipeWireCm.wire
  let ctxCells := TreeIO.tape ctxTree
  let s0 : Store HidePort Cell := Block.fill Unit (Walk.place src0 ctxTree [])
  let s1 : Store HidePort Cell := Sum.elim (Walk.bank src0 [] [] [] []) (fun _ => ctxCells)
  let s2 : Store HidePort Cell := Sum.elim (Walk.place src0 .nil []) (fun _ => ctxCells)
  let s3 : Store HidePort Cell := Sum.elim (Walk.place out0 .nil []) (fun _ => ctxCells)
  let s4 : Store HidePort Cell := Sum.elim (Walk.bank out0 [] [] [] []) (fun _ => ctxCells)
  let s5 : Store HidePort Cell := Block.fill Unit (Walk.place out0 ctxTree [])
  have hMoveOut : (Block.move (.inl .ctx : HidePort) (.inr ()) (by nofun)).Exec
      s0 s1 (4 * TreeIO.width ctxTree + 7) := by
    have h := Block.move_exec (.inl .ctx : HidePort) (.inr ()) (by nofun) (m := s0) (s := s1)
      (a := ctxCells) rfl rfl rfl rfl (by
        rintro (p|u) h1 h2
        · cases p <;> first | rfl | exact (h1 rfl).elim
        · cases u; exact (h2 rfl).elim)
    simpa only [ctxCells, TreeIO.tape_len] using h
  have hPushNil : (Order.Control.one pushNilRule).Exec s1 s2 1 := by
    apply Order.Control.exec
    rintro (p|u)
    · cases p <;> rfl
    · cases u; rfl
  have hWalk : (hideWalkLink.subcall (Walk.block ReachedResidentRecipeWireCm.emitter.code)).Exec
      s2 s3 (Walk.price ReachedResidentRecipeWireCm.emitter.code
        (ReachedResidentRecipeWireCm.emitter.fee m2) qs.length) :=
    hideWalkLink.subrun (Walk.Rounds.exec hRounds) (fun _ => rfl) (fun _ => rfl)
      (by rintro (_|u) h; cases h; cases u; rfl)
  have hClear : (Block.clear (.inl .ctx : HidePort)).Exec s3 s4 3 := by
    have h := Block.clear_exec (.inl .ctx : HidePort) (m := s3) (s := s4)
      (a := [.bit true]) rfl rfl (by
        rintro (p|u) h1
        · cases p <;> first | rfl | exact (h1 rfl).elim
        · cases u; rfl)
    simpa only [List.length_singleton] using h
  have hMoveIn : (Block.move (.inr () : HidePort) (.inl .ctx) (by nofun)).Exec
      s4 s5 (4 * TreeIO.width ctxTree + 7) := by
    have h := Block.move_exec (.inr () : HidePort) (.inl .ctx) (by nofun) (m := s4) (s := s5)
      (a := ctxCells) rfl rfl rfl rfl (by
        rintro (p|u) h1 h2
        · cases p <;> first | rfl | exact (h2 rfl).elim
        · cases u; exact (h1 rfl).elim)
    simpa only [ctxCells, TreeIO.tape_len] using h
  exact (((hMoveOut.seq hPushNil).seq hWalk).seq hClear).seq hMoveIn

/-! ### Part 4. Public `program`, `block`, `fee_fast`, `fee`, `reached_fast`, `reached`, & `fee_fast_rate` -/

noncomputable def program : T := step1Code

noncomputable def block : Block Walk.Port := (Walk.block step1Code).seq pass2Block

noncomputable def fee_fast (M_ctx M_item count : ℕ) : ℕ :=
  let m2 := 10 * M_item + 30
  let m1 := M_ctx + 40 * m2 + 60
  Walk.price step1Code m1 count + 1 +
    ((4 * M_ctx + 7) + 1 + 1 + 1 +
      Walk.price ReachedResidentRecipeWireCm.emitter.code
        (ReachedResidentRecipeWireCm.emitter.fee m2) count + 1 +
      3 + 1 + (4 * M_ctx + 7))

noncomputable def fee (M count : ℕ) : ℕ := fee_fast M M count

theorem reached_fast {N k : ℕ} {F : Family N k} {resident : T}
    (pos : 1 < N) (jobs : List (Source N k F resident)) (M_ctx M_item : ℕ)
    (visitsBound : ∀ s ∈ jobs, ResidentFieldRecipeCm.visits F s.id s.width ≤ M_ctx)
    (msgBound : ∀ s ∈ jobs, TreeIO.width (message s) ≤ M_ctx)
    (ctx : TreeIO.width (context N resident) ≤ M_ctx)
    (itemWeight : ∀ s ∈ jobs, ReachedResidentRecipeWireCm.weight (request s) ≤ M_item)
    (itemWire : ∀ s ∈ jobs, (wire s).length ≤ M_item) :
    block.Exec (Walk.place (batch message jobs) (context N resident) [])
      (Walk.place (jobs.flatMap wire) (context N resident) [])
      (fee_fast M_ctx M_item jobs.length) := by
  let m2 := 10 * M_item + 30
  let m1 := M_ctx + 40 * m2 + 60
  have hRounds1 : Walk.Rounds step1Code m1 (batch message jobs) (context N resident)
      (batch ReachedResidentRecipeWireCm.input (jobs.map request)) (context N resident)
      jobs.length := by
    induction jobs with
    | nil => exact .stop _
    | cons j js ih =>
      simp only [batch, List.map_cons, List.flatMap_cons, List.length_cons]
      have hjV := visitsBound j List.mem_cons_self
      have hjM := msgBound j List.mem_cons_self
      have hjW := itemWeight j List.mem_cons_self
      have hjIn : TreeIO.width (ReachedResidentRecipeWireCm.input (request j)) ≤ m2 :=
        (width_wireInput (request j)).trans (by omega)
      have hStep1 : Walk.Step step1Code m1 (message j) (context N resident)
          (segment (ReachedResidentRecipeWireCm.input (request j))) (context N resident) := by
        refine ⟨ResidentFieldRecipeCm.visits F j.id j.width +
          40 * TreeIO.width (ReachedResidentRecipeWireCm.input (request j)) + 60,
          step1_call pos j, ?_, ?_, ?_, ?_, ?_⟩
        · omega
        · omega
        · omega
        · omega
        · simp only [Packing.segment, List.length_append, TreeIO.tape_len, List.length_singleton]
          omega
      exact .step hStep1 (ih
        (fun s hs => visitsBound s (List.mem_cons_of_mem _ hs))
        (fun s hs => msgBound s (List.mem_cons_of_mem _ hs))
        (fun s hs => itemWeight s (List.mem_cons_of_mem _ hs))
        (fun s hs => itemWire s (List.mem_cons_of_mem _ hs)))
  have hPass1 := Walk.Rounds.exec hRounds1
  have hPass2 := pass2_exec (context N resident) (jobs.map request) M_item
    (fun q hq => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
      exact itemWeight s hs)
    (fun q hq => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
      exact itemWire s hs)
  have hFlat : (jobs.map request).flatMap ReachedResidentRecipeWireCm.wire = jobs.flatMap wire := by
    simp only [List.flatMap_map]
    rfl
  rw [hFlat, List.length_map] at hPass2
  refine (hPass1.seq hPass2).mono ?_
  unfold fee_fast
  dsimp only [m1, m2]
  omega

theorem reached {N k : ℕ} {F : Family N k} {resident : T}
    (pos : 1 < N) (jobs : List (Source N k F resident)) (M : ℕ)
    (numerical : ∀ s ∈ jobs, weight s ≤ M)
    (fits : ∀ s ∈ jobs, TreeIO.width (message s) ≤ M ∧ (wire s).length ≤ M)
    (ctx : TreeIO.width (context N resident) ≤ M) :
    block.Exec (Walk.place (batch message jobs) (context N resident) [])
      (Walk.place (jobs.flatMap wire) (context N resident) []) (fee M jobs.length) := by
  exact reached_fast pos jobs M M
    (fun s hs => by have := numerical s hs; unfold weight at this; omega)
    (fun s hs => (fits s hs).1)
    ctx
    (fun s hs => by have := numerical s hs; unfold weight at this; omega)
    (fun s hs => (fits s hs).2)

theorem fee_fast_rate {X : ℕ → Type} {η a : ℝ} {M_ctx M_item count : Cost X}
    (hCtx : Rate η M_ctx) (hItem : Rate 0 M_item) (hCount : Rate η count)
    (ha : 4 * η ≤ a) :
    Rate a (fun N x => fee_fast (M_ctx N x) (M_item N x) (count N x)) := by
  have hη : 0 ≤ η := hCtx.sign
  have h4 : η ≤ a := by linarith
  have c := Rate.c (X := X)
  have hm2 : Rate 0 (fun N x => 10 * M_item N x + 30) :=
    ((c 10).left hItem).add (c 30)
  have hm2Fee : Rate 0 (fun N x =>
      ReachedResidentRecipeWireCm.emitter.fee (10 * M_item N x + 30)) := by
    unfold BitTape.Packing.Emits.fee
    exact (((hm2.add (c 2)).pow _).add (c 2)).add hm2
  have hPass2Walk : Rate η (fun N x =>
      Walk.price ReachedResidentRecipeWireCm.emitter.code
        (ReachedResidentRecipeWireCm.emitter.fee (10 * M_item N x + 30)) (count N x)) :=
    Walk.price_rate ReachedResidentRecipeWireCm.emitter.code hm2Fee hCount
  have hm1 : Rate η (fun N x => M_ctx N x + 40 * (10 * M_item N x + 30) + 60) :=
    (hCtx.add (((c 40).left hm2).widen hη)).add ((c 60).widen hη)
  have hCubic : Rate (η + (η + η)) (fun N x =>
      TreeIO.cubic step1Code (600 * (M_ctx N x + 40 * (10 * M_item N x + 30) + 60 + 1))) :=
    TreeIO.cubic_rate step1Code ((c 600).left (hm1.add ((c 1).widen hη)))
  have hUnit1 : Rate (η + (η + η)) (fun N x =>
      Walk.unit step1Code (M_ctx N x + 40 * (10 * M_item N x + 30) + 60)) :=
    (hCubic.add (((c 12).left hm1).widen (by linarith))).add ((c 6).widen (by linarith))
  have hPass1 : Rate (4 * η) (fun N x =>
      Walk.price step1Code (M_ctx N x + 40 * (10 * M_item N x + 30) + 60) (count N x)) := by
    have hMain : Rate (η + (η + (η + η))) (fun N x =>
        count N x * (Walk.unit step1Code (M_ctx N x + 40 * (10 * M_item N x + 30) + 60) + 2)) :=
      hCount.mul (hUnit1.add ((c 2).widen (by linarith)))
    have hTail : Rate (η + η) (fun N x =>
        count N x * (M_ctx N x + 40 * (10 * M_item N x + 30) + 60) + 1) :=
      (hCount.mul hm1).add ((c 1).widen (by linarith))
    have hAll : Rate (4 * η) (fun N x =>
        count N x * (Walk.unit step1Code (M_ctx N x + 40 * (10 * M_item N x + 30) + 60) + 2) +
          1 + 1 + (count N x * (M_ctx N x + 40 * (10 * M_item N x + 30) + 60) + 1)) :=
      (((hMain.widen (by linarith)).add ((c 1).widen (by linarith))).add
        ((c 1).widen (by linarith))).add (hTail.widen (by linarith))
    exact hAll
  have hMove : Rate η (fun N x => 4 * M_ctx N x + 7) :=
    ((c 4).left hCtx).add ((c 7).widen hη)
  have hPass2 : Rate η (fun N x =>
      (4 * M_ctx N x + 7) + 1 + 1 + 1 +
        Walk.price ReachedResidentRecipeWireCm.emitter.code
          (ReachedResidentRecipeWireCm.emitter.fee (10 * M_item N x + 30)) (count N x) + 1 +
        3 + 1 + (4 * M_ctx N x + 7)) :=
    (((((((hMove.add ((c 1).widen hη)).add ((c 1).widen hη)).add ((c 1).widen hη)).add
      hPass2Walk).add ((c 1).widen hη)).add ((c 3).widen hη)).add ((c 1).widen hη)).add hMove
  exact ((hPass1.widen ha).add ((c 1).widen (by linarith))).add (hPass2.widen h4)

end ResidentRecipeLiteralQueueCm

#print axioms ResidentRecipeLiteralQueueCm.reached
#print axioms ResidentRecipeLiteralQueueCm.reached_fast
#print axioms ResidentRecipeLiteralQueueCm.fee_fast_rate
