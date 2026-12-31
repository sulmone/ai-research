module

public import RetimedMainNoiseSetupCm
public import SetupFromGeometryCm

public section

/-! Copy the mounted Main coefficient width into the original setup
seed. The address, basis closure and common probe horizon are preserved. -/
noncomputable section
namespace RetimedMainNoiseInstallCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (tape width)
open BitTape.Private

set_option autoImplicit false
set_option maxRecDepth 25500
set_option maxHeartbeats 2950000

abbrev Setup := FreshSetupPhaseCm.Tape
abbrev Tape := Setup ⊕ Option Bool

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def seedPort : Setup := .inl (.inr (some false))
@[expose] def sigmaPort : Tape := .inr none
private def scratch : Tape := .inr (some false)
private def flag : Tape := .inr (some true)

@[expose] def bank (setup : Store Setup Cell) (sigma reverse result : List Cell) : Store Tape Cell
  | .inl i => setup i
  | .inr none => sigma
  | .inr (some false) => reverse
  | .inr (some true) => result

@[expose] def replace (setup : Store Setup Cell) (v : List Cell) : Store Setup Cell :=
  fun i => if i=seedPort then v else setup i

private def adjustBody : T :=
  let seed := T.arg.fst
  let settings := seed.fst
  let params := settings.fst
  let widened := (T.arg.snd.mk params.snd).mk settings.snd
  (widened.mk seed.snd).mk (.literal (.bit true))

def adjust : T := .pair adjustBody .nil

theorem adjust_call (σ N n : ℕ) (u : T) :
    Call adjust (.pair (AddressPoolCm.seed N n u) (num σ))
      (.pair (RetimedMainNoiseAddressCm.seed σ N n u) (.bit true)) 35 := by
  apply Call.body
  have arg : Within .arg (.pair (.pair (AddressPoolCm.seed N n u) (num σ)) adjust)
      (.pair (AddressPoolCm.seed N n u) (num σ)) 2 := .arg
  have settings := arg.left.left
  have wide := (arg.right.mk settings.left.right).mk settings.right
  exact ((wide.mk arg.left.right).mk Within.literal).mono (by decide)

private def queryLink : Link Pair.Port Tape where
  toSlot | .x => some sigmaPort | .arg => some scratch | .first => some (.inl seedPort) | .second => some flag
  fromSlot
    | .inr none => some .x
    | .inr (some false) => some .arg
    | .inr (some true) => some .second
    | .inl (.inl (.inr (some false))) => some .first
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (((i | (_ | b)) | (_ | s)) | (_ | f)) j h
    · cases h
    · cases h
    · cases b <;> cases h; rfl
    · cases h
    · cases h
    · cases h; rfl
    · cases f <;> cases h <;> rfl

private def reverseSeed := Move.turn (.inl seedPort) scratch (by nofun)
private def cleanup := Block.clear flag

def patch := (reverseSeed.seq (queryLink.subcall (Query.block adjust))).seq cleanup

def price (σ N n : ℕ) (u : T) :=
  width (AddressPoolCm.seed N n u)+1+1+
    Query.fee adjust (num σ) (AddressPoolCm.seed N n u) (RetimedMainNoiseAddressCm.seed σ N n u) true 35+
    1+3

theorem mounted (m : Store Setup Cell) (σ N n : ℕ) (u : T)
    (seed : m seedPort = tape (AddressPoolCm.seed N n u)) :
    patch.Exec (bank m (tape (num σ)) [] [])
      (bank (replace m (tape (RetimedMainNoiseAddressCm.seed σ N n u))) (tape (num σ)) [] [])
      (price σ N n u) := by
  let before := bank m (tape (num σ)) [] []
  let old := tape (AddressPoolCm.seed N n u)
  let moved := bank (replace m []) (tape (num σ)) old.reverse []
  let written := bank (replace m (tape (RetimedMainNoiseAddressCm.seed σ N n u))) (tape (num σ)) [] [.bit true]
  let done := bank (replace m (tape (RetimedMainNoiseAddressCm.seed σ N n u))) (tape (num σ)) [] []
  have reverse : reverseSeed.Exec before moved (old.length+1) := by
    apply Move.turn_exec _ _ (by nofun) (m:=before) (s:=moved) (x:=old) (z:=[])
    · exact seed
    · rfl
    · simp [moved, bank, replace, seedPort]
    · simp [moved, bank, scratch]
    · rintro (i | (_ | b)) h g
      · change m i = replace m [] i
        rw [replace, ite_eq_right (by intro eq; exact h (congrArg Sum.inl eq))]
      · rfl
      · cases b <;> first | rfl | exact (g rfl).elim
  have made := queryLink.subrun (Query.exec (adjust_call σ N n u)) (m:=moved) (s:=written)
    (by intro i; cases i <;> simp [Link.get, queryLink, moved, bank, replace, seedPort, Query.input, Pair.setup, sigmaPort, scratch, flag, old])
    (by intro i; cases i <;> rfl)
    (by
      rintro (i | (_ | b)) outside
      · have h : i ≠ seedPort := by
          intro eq; subst i; cases outside
        simp [moved, written, bank, replace, h]
      · cases outside
      · cases b <;> cases outside)
  have clear : cleanup.Exec written done 3 := by
    apply Block.clear_exec flag (a := [.bit true]) rfl rfl
    rintro (_ | (_ | b)) outside <;> first | rfl | cases b <;> first | rfl | exact (outside rfl).elim
  rw [show old.length=width (AddressPoolCm.seed N n u) from TreeIO.tape_len _] at reverse
  exact (reverse.seq made).seq clear

end RetimedMainNoiseInstallCm

#print axioms RetimedMainNoiseInstallCm.mounted
