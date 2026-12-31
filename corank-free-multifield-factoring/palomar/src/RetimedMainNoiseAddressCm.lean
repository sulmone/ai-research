module

public import RetimedMainNoisePoolCm
public import AddressPoolCm
public import Batteries.Tactic.OpenPrivate
import all AddressPoolCm

@[expose] public section

/-! The address controller keeps its original program. The saved
numerical seed supplies the exact width at the reached address. -/
noncomputable section
namespace RetimedMainNoiseAddressCm

open BitTape BitXCode BitYCost
open BitTape.ScanReader (state waiting buffer)
open BitTape.Packing
open BitTape.Packing.Wire
open BitYSetup.Field (InitR Strong OutcomeR baseForm headValue)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open AddressPoolCm (bank layout prepare preparePrice start block)
open LiveSharedPoolCm (Tape)
open private layoutBody catLink layoutLink arm addressLink flag live stop from AddressPoolCm

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 3100000

def seed (σ N n : ℕ) (u : T) :=
  T.pair (BitYGaussian.settings σ N.size)
    (.pair (num (n+2)) (.pair (num N) (.pair (num n) u)))

def prepared {N : ℕ} (σ n : ℕ) (u : T) :
    Outcome N (ℕ × ℕ) → T × Bool
  | .failed => (FreshAddressTapeCm.answer (.failed : Outcome N (ℕ × ℕ)), false)
  | .factor d h => (FreshAddressTapeCm.answer (.factor d h : Outcome N (ℕ × ℕ)), false)
  | .row (Q,r) => (buffer (RetimedMainNoiseSlotCm.header σ N n Q r u) [], true)

theorem layout_call {N : ℕ} (σ n : ℕ) (u : T) (o : Outcome N (ℕ × ℕ)) :
    let job := prepared σ n u o
    Call layout (.pair (FreshAddressTapeCm.answer o) (seed σ N n u))
      (.pair job.1 (.bit job.2)) 90 := by
  apply Call.body
  let ρ := TreeIO.frame layoutBody (.pair (FreshAddressTapeCm.answer o) (seed σ N n u)) .nil
  have a : Within .arg ρ (.pair (FreshAddressTapeCm.answer o) (seed σ N n u)) 2 := Within.arg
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

theorem prepare_exec {N : ℕ} (σ n fields : ℕ) (u : T) (o : Outcome N (ℕ × ℕ))
    (used : List Bool) (archive : List Cell) :
    let answer := FreshAddressTapeCm.answer o
    let result := prepared σ n u o
    prepare.Exec (bank (state used answer false) (seed σ N n u) fields archive)
      (bank (Pair.setup [] [] [] (Compact.bin result.2.toNat)) result.1 fields archive)
      (preparePrice answer (seed σ N n u) result.1 result.2 used) := by
  intro a result
  let clean := bank (Pair.setup (TreeIO.tape a) [] [] []) (seed σ N n u) fields archive
  let catOut : Store Tape Cell := fun i => if i = .inr (some false)
    then TreeIO.tape a ++ TreeIO.tape (seed σ N n u)
    else bank (fun _ => []) (seed σ N n u) fields archive i
  let armed := bank (Pair.setup [] [] [] [Cell.bit true]) (.pair a (seed σ N n u)) fields archive
  have wiped := Block.clear_exec (.inl .arg : Tape) (m := bank (state used a false) (seed σ N n u) fields archive)
    (s := clean) (a := bits used.reverse) rfl rfl (by
      rintro (port | (_ | b)) h
      · cases port <;> first | rfl | exact (h rfl).elim
      · rfl
      · cases b <;> rfl)
  have copied := catLink.subrun (Wire.Cat.exec (TreeIO.tape a) (TreeIO.tape (seed σ N n u)))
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
  have opened := layoutLink.subrun (TreeIO.one (layout_call σ n u o))
    (m := armed)
    (s := bank (Pair.setup [] [] [] (Compact.bin result.2.toNat)) result.1 fields archive)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (port | (_ | b)) h
      · cases port <;> first | rfl | cases h
      · rfl
      · cases b <;> first | rfl | cases h)
  exact ((wiped.seq copied).seq mark).seq opened

theorem mounted_address {N M : ℕ} [NeZero N] (σ n fields : ℕ) (u : T)
    {bits tail : List Bool} {o : Outcome N (ℕ × ℕ)}
    (hit : (FreshAddressTapeCm.reader N M).read bits = some (o, tail)) :
    ∃ used, bits = used ++ tail ∧ used.length ≤ FreshAddressTapeCm.cap N M ∧
      (start.seq prepare.draw).Exec
        (bank (waiting (FreshAddressTapeCm.header N M) []) (seed σ N n u) fields [])
        (bank (Pair.setup [] [] [] (Compact.bin (prepared σ n u o).2.toNat)) (prepared σ n u o).1 fields [])
        used (FreshAddressTapeCm.price N M + 1 +
          preparePrice (FreshAddressTapeCm.answer o) (seed σ N n u)
            (prepared σ n u o).1 (prepared σ n u o).2 used) := by
  obtain ⟨used, split, short, physical⟩ := FreshAddressTapeCm.address_exec hit
  have addr := addressLink.drawRun physical
    (m := bank (waiting (FreshAddressTapeCm.header N M) []) (seed σ N n u) fields [])
    (s := bank (state used (FreshAddressTapeCm.answer o) false) (seed σ N n u) fields [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | b)) unmatched
      · cases unmatched
      · rfl
      · cases b <;> rfl)
  refine ⟨used, split, short, ?_⟩
  simpa only [start, List.append_nil] using addr.seq (prepare_exec σ n fields u o used []).draw

theorem row_exec {σ N n M A D K W fields Q r : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (fit : RetimedMainNoiseSlotCm.ReplyFits σ N n Q r A D K u W)
    {bits rest tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (chosen : (FreshAddressTapeCm.reader N M).read bits = some (.row (Q,r), rest))
    (pool : RetimedMainNoisePoolCm.poolRun σ (baseForm N n) Q r fields rest = some (outs, tail)) :
    ∃ address coins vrows, bits = (address ++ coins) ++ tail ∧
      List.Forall₂ (OutcomeR N (Strong n)) outs vrows ∧
      block.Exec (bank (waiting (FreshAddressTapeCm.header N M) []) (seed σ N n u) fields [])
        (LiveSharedPoolCm.idle (RetimedMainNoiseSlotCm.header σ N n Q r u) 0
          (LiveSharedPoolCm.archiveRows vrows [])) (address ++ coins)
        (FreshAddressTapeCm.price N M + 1 +
          preparePrice (FreshAddressTapeCm.answer (Outcome.row (Q,r) : Outcome N (ℕ × ℕ)))
            (seed σ N n u) (buffer (RetimedMainNoiseSlotCm.header σ N n Q r u) []) true address + 1 +
          (3 + 1 + RetimedMainNoisePoolCm.price σ N n Q r A D K W fields u + 2)) := by
  obtain ⟨address, split, _, addrRun⟩ := mounted_address σ n fields u chosen
  obtain ⟨coins, answers, exactPool, records, fieldRun⟩ :=
    RetimedMainNoisePoolCm.pool_exec init left right calls fit [] pool
  let mid := bank (Pair.setup [] [] [] (Compact.bin 1))
    (buffer (RetimedMainNoiseSlotCm.header σ N n Q r u) []) fields []
  let blank := LiveSharedPoolCm.idle (RetimedMainNoiseSlotCm.header σ N n Q r u) fields []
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


end RetimedMainNoiseAddressCm

#print axioms RetimedMainNoiseAddressCm.row_exec
