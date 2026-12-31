module

public import LiveSharedPoolCm

public section

/-! Keep the runtime configuration across the address draw and mount
the reached row in the coefficient observer's shared header. -/
noncomputable section
namespace AddressPoolCm

open BitTape BitXCode BitYCost
open BitTape.Packing
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (InitR Strong OutcomeR baseForm)
open BitTape.ScanReader (waiting state buffer)
open LiveSharedPoolCm (Tape)

@[expose] def seed (N n : ℕ) (u : T) :=
  T.pair (BitYGaussian.settings (SharedRootDrawCm.noise N) N.size)
    (.pair (num (n+2)) (.pair (num N) (.pair (num n) u)))

private def layoutBody : T :=
  let head := T.arg.fst.fst.fst
  let config := T.arg.snd
  let job := T.mk config.fst
    (.mk config.snd.fst (.mk config.snd.snd.fst
      (.mk config.snd.snd.snd.fst (.mk config.snd.snd.snd.snd head))))
  let ready := T.mk (.literal (.bits [])) job
  let stop := T.mk T.arg.fst (.literal (.bit false))
  .branch head.fst stop
    (.branch head.fst.snd (.mk ready (.literal (.bit true))) stop)

def layout : T := .pair layoutBody .nil

@[expose] def prepared {N : ℕ} (n : ℕ) (u : T) :
    Outcome N (ℕ × ℕ) → T × Bool
  | .failed => (FreshAddressTapeCm.answer (.failed : Outcome N (ℕ × ℕ)), false)
  | .factor d h => (FreshAddressTapeCm.answer (.factor d h : Outcome N (ℕ × ℕ)), false)
  | .row (Q,r) => (buffer (SharedSlotTapeCm.header N n Q r u) [], true)

theorem layout_call {N : ℕ} (n : ℕ) (u : T) (o : Outcome N (ℕ × ℕ)) :
    let job := prepared n u o
    Call layout (.pair (FreshAddressTapeCm.answer o) (seed N n u))
      (.pair job.1 (.bit job.2)) 90 := by
  apply Call.body
  let ρ := TreeIO.frame layoutBody (.pair (FreshAddressTapeCm.answer o) (seed N n u)) .nil
  have a : Within .arg ρ (.pair (FreshAddressTapeCm.answer o) (seed N n u)) 2 := Within.arg
  have config := a.right
  cases o with
  | failed =>
    exact (Within.no a.left.left.left.left (a.left.mk Within.literal)).mono (by decide)
  | factor d proper =>
    exact (Within.yes a.left.left.left.left
      (Within.yes a.left.left.left.left.right (a.left.mk Within.literal))).mono (by decide)
  | row pair =>
    obtain ⟨Q,r⟩ := pair
    have head := a.left.left.left
    have job := config.left.mk (config.right.left.mk
      (config.right.right.left.mk (config.right.right.right.left.mk
        (config.right.right.right.right.mk head))))
    exact (Within.yes head.left (Within.no head.left.right
      ((Within.literal.mk job).mk Within.literal))).mono (by decide)

@[expose] def bank (p : Store Pair.Port Cell) (config : T) (n : ℕ) (archive : List Cell) : Store Tape Cell
  | .inl i => p i
  | .inr none => Arena.tally n
  | .inr (some false) => TreeIO.tape config
  | .inr (some true) => archive

private def addressLink : Link Pair.Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i port h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def catLink : Link Once.Port Tape where
  toSlot | .x => some (.inl .x) | .out => some (.inr (some false))
  fromSlot | .inl .x => some .x | .inr (some false) => some .out | _ => none
  forward := by intro i port h; cases i <;> cases h <;> rfl
  backward := by
    rintro (port | (_ | b)) i h
    · cases port <;> cases h; rfl
    · cases h
    · cases b <;> cases h; rfl

private def layoutLink : Link Pair.Port Tape where
  toSlot | .x => some (.inr (some false)) | i => some (.inl i)
  fromSlot
    | .inl .arg => some .arg | .inl .first => some .first | .inl .second => some .second
    | .inr (some false) => some .x | _ => none
  forward := by intro i port h; cases i <;> cases h <;> rfl
  backward := by
    rintro (port | (_ | b)) i h
    · cases port <;> cases h <;> rfl
    · cases h
    · cases b <;> cases h; rfl

private def clear := Block.clear (.inl .arg : Tape)
private def cat := catLink.subcall Wire.Cat.block
private def arm := Order.Control.one (fun (_ : View Tape Cell) i =>
  match i with
  | .inl .second => .push (.bit true)
  | .inr (some false) => .push (.bit false)
  | _ => .stay)

def prepare := ((clear.seq cat).seq arm).seq (layoutLink.subcall (TreeIO.body layout))

def preparePrice (answer seed result : T) (active : Bool) (used : List Bool) :=
  (bits used.reverse).length + 2 + 1 + (2 * (TreeIO.tape answer).length + 2) + 1 + 1 + 1 +
    TreeIO.bill layout (.pair answer seed) result active 90

theorem prepare_exec {N : ℕ} (n fields : ℕ) (u : T) (o : Outcome N (ℕ × ℕ))
    (used : List Bool) (archive : List Cell) :
    let answer := FreshAddressTapeCm.answer o
    let result := prepared n u o
    prepare.Exec (bank (state used answer false) (seed N n u) fields archive)
      (bank (Pair.setup [] [] [] (Compact.bin result.2.toNat)) result.1 fields archive)
      (preparePrice answer (seed N n u) result.1 result.2 used) := by
  intro a result
  let clean := bank (Pair.setup (TreeIO.tape a) [] [] []) (seed N n u) fields archive
  let catOut : Store Tape Cell := fun i => if i = .inr (some false)
    then TreeIO.tape a ++ TreeIO.tape (seed N n u)
    else bank (fun _ => []) (seed N n u) fields archive i
  let armed := bank (Pair.setup [] [] [] [Cell.bit true]) (.pair a (seed N n u)) fields archive
  have wiped := Block.clear_exec (.inl .arg : Tape) (m := bank (state used a false) (seed N n u) fields archive)
    (s := clean) (a := bits used.reverse) rfl rfl (by
      rintro (port | (_ | b)) h
      · cases port <;> first | rfl | exact (h rfl).elim
      · rfl
      · cases b <;> rfl)
  have copied := catLink.subrun (Wire.Cat.exec (TreeIO.tape a) (TreeIO.tape (seed N n u)))
    (m := clean) (s := catOut) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (port | (_ | b)) h
      · cases port <;> first | rfl | cases h
      · rfl
      · cases b <;> first | rfl | cases h)
  have mark : arm.Exec catOut armed 1 := by
    apply Order.Control.exec
    rintro (port | (_ | b))
    · cases port <;> rfl
    · rfl
    · cases b
      · simp [catOut, armed, bank, TreeIO.tape, TreeIO.word, bits, Cmd.act]
      · rfl
  have opened := layoutLink.subrun (TreeIO.one (layout_call n u o))
    (m := armed)
    (s := bank (Pair.setup [] [] [] (Compact.bin result.2.toNat)) result.1 fields archive)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (port | (_ | b)) h
      · cases port <;> first | rfl | cases h
      · rfl
      · cases b <;> first | rfl | cases h)
  exact ((wiped.seq copied).seq mark).seq opened

def start := addressLink.drawSub FreshAddressTapeCm.block

private def flag (v : View Tape Cell) := (v (.inl .second)).isSome

private def live := (Block.clear (.inl .second : Tape)).draw.seq LiveSharedPoolCm.block

private def stop := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw

def block := (start.seq prepare.draw).seq (Draw.Block.choose flag live stop)

theorem mounted_address {N M : ℕ} [NeZero N] (n fields : ℕ) (u : T)
    {bits tail : List Bool} {o : Outcome N (ℕ × ℕ)}
    (hit : (FreshAddressTapeCm.reader N M).read bits = some (o, tail)) :
    ∃ used, bits = used ++ tail ∧ used.length ≤ FreshAddressTapeCm.cap N M ∧
      (start.seq prepare.draw).Exec
        (bank (waiting (FreshAddressTapeCm.header N M) []) (seed N n u) fields [])
        (bank (Pair.setup [] [] [] (Compact.bin (prepared n u o).2.toNat)) (prepared n u o).1 fields [])
        used (FreshAddressTapeCm.price N M + 1 +
          preparePrice (FreshAddressTapeCm.answer o) (seed N n u)
            (prepared n u o).1 (prepared n u o).2 used) := by
  obtain ⟨used, split, short, physical⟩ := FreshAddressTapeCm.address_exec hit
  have addr := addressLink.drawRun physical
    (m := bank (waiting (FreshAddressTapeCm.header N M) []) (seed N n u) fields [])
    (s := bank (state used (FreshAddressTapeCm.answer o) false) (seed N n u) fields [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | b)) unmatched
      · cases unmatched
      · rfl
      · cases b <;> rfl)
  refine ⟨used, split, short, ?_⟩
  simpa only [start, List.append_nil] using addr.seq (prepare_exec n fields u o used []).draw

theorem row_exec {N n M A D K W fields Q r : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (fit : SharedSlotTapeCm.ReplyFits N n Q r A D K u W)
    {bits rest tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (chosen : (FreshAddressTapeCm.reader N M).read bits = some (.row (Q,r), rest))
    (pool : SharedRootDrawCm.poolRun (baseForm N n) Q r fields rest = some (outs, tail)) :
    ∃ address coins vrows, bits = (address ++ coins) ++ tail ∧
      List.Forall₂ (OutcomeR N (Strong n)) outs vrows ∧
      block.Exec (bank (waiting (FreshAddressTapeCm.header N M) []) (seed N n u) fields [])
        (LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) 0
          (LiveSharedPoolCm.archiveRows vrows [])) (address ++ coins)
        (FreshAddressTapeCm.price N M + 1 +
          preparePrice (FreshAddressTapeCm.answer (Outcome.row (Q,r) : Outcome N (ℕ × ℕ)))
            (seed N n u) (buffer (SharedSlotTapeCm.header N n Q r u) []) true address + 1 +
          (3 + 1 + LiveSharedPoolCm.price N n Q r A D K W fields u + 2)) := by
  obtain ⟨address, split, _, addrRun⟩ := mounted_address n fields u chosen
  obtain ⟨coins, answers, exactPool, records, fieldRun⟩ :=
    LiveSharedPoolCm.pool_exec init left right calls fit [] pool
  let mid := bank (Pair.setup [] [] [] (Compact.bin 1))
    (buffer (SharedSlotTapeCm.header N n Q r u) []) fields []
  let blank := LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) fields []
  have wipe := Block.clear_exec (.inl .second : Tape) (m := mid) (s := blank)
    (a := Compact.bin 1) rfl rfl (by
      rintro (port | (_ | b)) other
      · cases port <;> first | rfl | exact (other rfl).elim
      · rfl
      · cases b <;> rfl)
  have ahead := wipe.draw.seq fieldRun
  rw [List.nil_append] at ahead
  have next := Draw.Block.choose_yes (D := stop) (cond := flag) rfl ahead
  have whole := addrRun.seq next
  exact ⟨address, coins, answers, by rw [split, exactPool, List.append_assoc], records, whole⟩

theorem stop_exec {N M : ℕ} [NeZero N] (n fields : ℕ) (u : T)
    {bits tail : List Bool} {o : Outcome N (ℕ × ℕ)}
    (chosen : (FreshAddressTapeCm.reader N M).read bits = some (o, tail))
    (noRow : (prepared n u o).2 = false) :
    ∃ used, bits = used ++ tail ∧ used.length ≤ FreshAddressTapeCm.cap N M ∧
      block.Exec (bank (waiting (FreshAddressTapeCm.header N M) []) (seed N n u) fields [])
        (bank (fun _ => []) (prepared n u o).1 fields []) used
        (FreshAddressTapeCm.price N M + 1 +
          preparePrice (FreshAddressTapeCm.answer o) (seed N n u)
            (prepared n u o).1 false used + 1 + (1 + 2)) := by
  obtain ⟨used, split, short, mounted⟩ := mounted_address n fields u chosen
  rw [noRow] at mounted
  have empty : Pair.setup [] [] [] (Compact.bin false.toNat) = (fun _ => []) := by
    funext i
    cases i <;> rfl
  rw [empty] at mounted
  let output := bank (fun _ => []) (prepared n u o).1 fields []
  have done : stop.Exec output output [] 1 :=
    (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have bypass := Draw.Block.choose_no (P := live) (cond := flag) rfl done
  refine ⟨used, split, short, ?_⟩
  simpa only [block, List.append_nil] using mounted.seq bypass

end AddressPoolCm

#print axioms AddressPoolCm.prepare_exec
#print axioms AddressPoolCm.row_exec
#print axioms AddressPoolCm.stop_exec
