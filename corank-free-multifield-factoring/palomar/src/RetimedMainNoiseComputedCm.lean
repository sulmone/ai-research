module

public import RetimedMainNoiseInstallCm
public import RetimedMainSigmaNumbersCm
public import Batteries.Tactic.OpenPrivate
import all RetimedMainNoiseInstallCm

public section

/-! Compute the exact Main width from the binary frame numerals and
install it in the prepared setup seed, without any fair draw. -/
noncomputable section
namespace RetimedMainNoiseComputedCm

open BitTape BitXCode
open BitTape.TreeIO (tape state width)
open RetimedMainNoiseInstallCm (Setup Tape bank seedPort sigmaPort replace patch)
open RetimedMainSigmaNumbersCm (Frame input sigma printed)
open private flag from RetimedMainNoiseInstallCm

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

private def link : Link Pair.Port Tape where
  toSlot | .x => some sigmaPort | .second => some flag | _ => none
  fromSlot | .inr none => some .x | .inr (some true) => some .second | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_ | (_ | b)) i h
    · cases h
    · cases h; rfl
    · cases b <;> cases h; rfl

private def clear := Block.clear flag

def block := ((link.subcall RetimedMainSigmaNumbersCm.block).seq clear).seq patch

@[expose] def price (f : Frame) (n : ℕ) (u : T) :=
  TreeIO.bill RetimedMainSigmaNumbersCm.program (input f) (num (sigma f)) true
    (RetimedMainSigmaNumbersCm.visits f) + 1 + 3 + 1 +
      RetimedMainNoiseInstallCm.price (sigma f) f.N n u

theorem run (m : Store Setup Cell) (f : Frame) (n : ℕ) (u : T)
    (stored : m seedPort = tape (AddressPoolCm.seed f.N n u)) :
    block.Exec (bank m (tape (input f)) [] [.bit true])
      (bank (replace m (tape (RetimedMainNoiseAddressCm.seed (sigma f) f.N n u)))
        (tape (num (sigma f))) [] []) (price f n u) := by
  let frame := tape (num (sigma f))
  let ready := bank m frame [] [.bit true]
  let cleared := bank m frame [] []
  have counted := link.subrun (RetimedMainSigmaNumbersCm.run f)
    (m := bank m (tape (input f)) [] [.bit true]) (s := ready)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (_ | (_ | b)) h; rfl; cases h; cases b <;> rfl)
  have empty : clear.Exec ready cleared 3 := by
    apply Block.clear_exec flag (a := [.bit true]) rfl rfl
    rintro (_ | (_ | b)) h <;> first | rfl | cases b <;> first | rfl | exact (h rfl).elim
  have installed := RetimedMainNoiseInstallCm.mounted m (sigma f) f.N n u stored
  exact (counted.seq empty).seq installed

theorem exact (m : Store Setup Cell) {N : ℕ} (pos : 0<N) (B : ℚ) (n : ℕ) (u : T)
    (stored : m seedPort = tape (AddressPoolCm.seed N n u)) :
    block.Exec (bank m (tape (input (printed N B))) [] [.bit true])
      (bank (replace m (tape (RetimedMainNoiseAddressCm.seed (Wave3GPrivateTenMainInputs.sigma N B) N n u)))
        (tape (num (Wave3GPrivateTenMainInputs.sigma N B))) [] []) (price (printed N B) n u) := by
  simpa only [RetimedMainSigmaNumbersCm.sigma_exact pos, show (printed N B).N=N from rfl] using run m (printed N B) n u stored

end RetimedMainNoiseComputedCm

#print axioms RetimedMainNoiseComputedCm.exact
