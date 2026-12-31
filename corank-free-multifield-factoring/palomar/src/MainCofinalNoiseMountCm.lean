module

public import RetimedMainNoiseComputedCm
public import PlannedCompactSetupCm
public import RetimedMainSigmaFrameCm

public section

/-! Read the binary Main width parameters in the saved cofinal plan,
compute σ, and install it on the original Main setup register. -/
noncomputable section
namespace MainCofinalNoiseMountCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (tape state)
open ProbePlanNumbersCm (Query)
open RetimedMainNoiseInstallCm (seedPort sigmaPort)
open RetimedMainSigmaNumbersCm (printed input)
open RetimedMainNoiseComputedCm (price)

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3100000

abbrev Tape := PlannedCompactSetupCm.Tape

local instance sumEq {A B : Type} [DecidableEq A] [DecidableEq B] : DecidableEq (A ⊕ B)
  | .inl a, .inl b => if h : a=b then isTrue (congrArg Sum.inl h) else isFalse (fun e => h (Sum.inl.inj e))
  | .inl _, .inr _ => isFalse (by nofun)
  | .inr _, .inl _ => isFalse (by nofun)
  | .inr a, .inr b => if h : a=b then isTrue (congrArg Sum.inr h) else isFalse (fun e => h (Sum.inr.inj e))

local instance tapeEq : DecidableEq Tape :=
  inferInstanceAs (DecidableEq (((Compact.Stack ⊕ ((Pair.Port ⊕ Option Bool) ⊕ Option Bool)) ⊕ Bool) ⊕
    (Unit ⊕ ProbeSourceMountCm.Port)))

@[expose] def planPort : Tape := .inr (.inl ())
@[expose] def phasePort (i : FreshSetupPhaseCm.Tape) : Tape := .inl (.inl (.inr i))
@[expose] def numberPort : Tape := .inr (.inr .geometry)
@[expose] def scratch : Tape := .inr (.inr .prep)
@[expose] def flag : Tape := .inr (.inr .flag)

@[expose] def replace (m : Store Tape Cell) (slot : Tape) (cells : List Cell) : Store Tape Cell :=
  fun i => if i=slot then cells else m i

@[expose] def seedReplace (m : Store Tape Cell) (σ N n : ℕ) (u : T) :=
  replace m (phasePort seedPort) (tape (RetimedMainNoiseAddressCm.seed σ N n u))

private def selectedBody : T :=
  let rates := T.arg.snd.snd.snd.fst
  let knobs := T.arg.fst.mk (rates.fst.mk rates.snd.fst)
  .app (.literal RetimedMainSigmaFrameCm.program) knobs

def selected : T := .pair selectedBody .nil

theorem selected_call (q : Query) (B : ℚ) (a b : ℕ) (positive : 0 < b)
    (floor : B=ScheduledThresholdCm.coefficient a b) (rest : T)
    (head : q.tail.left = .pair (num a) (.pair (num b) rest)) :
    Call selected (ProbePlanNumbersCm.saved q) (.pair (input (printed q.N B)) (.bit true))
      (RetimedMainSigmaFrameCm.cost ⟨q.N,a,b,q.positive,positive⟩+40) := by
  apply Call.body
  have whole : Within .arg (.pair (ProbePlanNumbersCm.saved q) selected) (ProbePlanNumbersCm.saved q) 2 := .arg
  have rates := whole.right.right.right.fst
  change Within _ _ q.tail.left _ at rates
  rw [head] at rates
  have read := (RetimedMainSigmaFrameCm.exact ⟨q.N,a,b,q.positive,positive⟩).run Within.literal
    (whole.left.mk (rates.left.mk rates.right.left))
  rw [floor]
  exact read.mono (by omega)

private def unpackLink : Link Pair.Port Tape where
  toSlot | .x => some numberPort | .second => some flag | _ => none
  fromSlot | .inr (.inr .geometry) => some .x | .inr (.inr .flag) => some .second | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_ | (_ | r)) i h
    · cases h
    · cases h
    · cases r <;> cases h <;> rfl

private def installerLink : Link RetimedMainNoiseInstallCm.Tape Tape where
  toSlot | .inl i => some (phasePort i)
         | .inr none => some numberPort
         | .inr (some false) => some scratch
         | .inr (some true) => some flag
  fromSlot
    | .inl (.inl (.inr i)) => some (.inl i)
    | .inr (.inr .geometry) => some (.inr none)
    | .inr (.inr .prep) => some (.inr (some false))
    | .inr (.inr .flag) => some (.inr (some true))
    | _ => none
  forward := by rintro (i | (_ | b)) j h <;> first | cases h; rfl | cases b <;> cases h <;> rfl
  backward := by
    rintro (((i | b) | z) | (_ | r)) j h
    · cases h
    · cases h; rfl
    · cases h
    · cases h
    · cases r <;> cases h <;> rfl

private def copied := Block.copy planPort numberPort (by decide)

private def arm := Order.Control.one (fun (_ : View Tape Cell) i =>
  if i=flag then Cmd.push (Cell.bit true) else Cmd.stay)

private def unpack := unpackLink.subcall (TreeIO.body selected)
private def install := installerLink.subcall RetimedMainNoiseComputedCm.block
private def clear := Block.clear numberPort

def block := ((((copied.seq arm).seq unpack).seq install).seq clear)

theorem run (q : Query) (B : ℚ) (n : ℕ) (u : T) (m : Store Tape Cell)
    (a b : ℕ) (positive : 0 < b) (floor : B=ScheduledThresholdCm.coefficient a b) (rest : T)
    (rates : q.tail.left = .pair (num a) (.pair (num b) rest))
    (saved : m planPort=tape (ProbePlanNumbersCm.saved q))
    (seed : m (phasePort seedPort)=tape (AddressPoolCm.seed q.N n u))
    (numberEmpty : m numberPort=[]) (scratchEmpty : m scratch=[]) (flagEmpty : m flag=[]) :
    ∃ paid, block.Exec m (seedReplace m (Wave3GPrivateTenMainInputs.sigma q.N B) q.N n u) paid := by
  let plan := tape (ProbePlanNumbersCm.saved q)
  let frame := printed q.N B
  let σ := Wave3GPrivateTenMainInputs.sigma q.N B
  let first := replace m numberPort plan
  let armed := replace first flag [.bit true]
  let numeric := replace (replace m numberPort (tape (input frame))) flag [.bit true]
  let seeded := seedReplace m σ q.N n u
  let complete := replace seeded numberPort (tape (num σ))
  have copy := Block.copy_exec planPort numberPort (by decide) (m:=m) (s:=first) saved numberEmpty
    (by simp [first,replace,plan]) (by intro j h; simp [first, replace, h])
  have go : arm.Exec first armed 1 := by
    apply Order.Control.exec
    intro i
    by_cases eq : i=flag
    · subst i
      simp [armed, first, replace, flag, numberPort, Cmd.act]; exact flagEmpty
    · simp [armed, replace, eq, Cmd.act]
  have selected := selected_call q B a b positive floor rest rates
  have got := unpackLink.subrun (TreeIO.one selected) (m:=armed) (s:=numeric)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl)
    (by
      rintro (_ | (_ | r)) h
      · rfl
      · rfl
      · cases r <;> first | rfl | cases h)
  let phase := fun i => m (phasePort i)
  have computed := RetimedMainNoiseComputedCm.exact phase q.positive B n u seed
  have linked := installerLink.subrun computed (m:=numeric) (s:=complete)
    (by
      rintro (i | (_ | b))
      · rfl
      · simp [Link.get, installerLink, numeric, replace, numberPort, flag, RetimedMainNoiseInstallCm.bank, frame]
      · cases b
        · simpa [Link.get, installerLink, numeric, replace, numberPort, flag, scratch,
            RetimedMainNoiseInstallCm.bank] using scratchEmpty.symm
        · simp [Link.get, installerLink, numeric, replace, numberPort, flag, RetimedMainNoiseInstallCm.bank])
    (by
      rintro (i | (_ | b))
      · by_cases eq : i = seedPort
        · subst i
          simp [Link.get, installerLink, complete, seeded, seedReplace, replace, RetimedMainNoiseInstallCm.bank,
            RetimedMainNoiseInstallCm.replace, phasePort, σ, numberPort]
        · simp [Link.get, installerLink, complete, seeded, seedReplace, replace, RetimedMainNoiseInstallCm.bank,
            RetimedMainNoiseInstallCm.replace, phase, phasePort, numberPort, eq]
      · simp [Link.get, installerLink, complete, replace, numberPort, RetimedMainNoiseInstallCm.bank, σ]
      · cases b
        · simpa [Link.get, installerLink, complete, seeded, seedReplace, replace, numberPort, scratch, phasePort,
            RetimedMainNoiseInstallCm.bank] using scratchEmpty.symm
        · simpa [Link.get, installerLink, complete, seeded, seedReplace, replace, numberPort, flag, phasePort,
            RetimedMainNoiseInstallCm.bank] using flagEmpty.symm)
    (by
      rintro (((i | b) | j) | (_ | r)) h
      · rfl
      · cases h
      · cases j <;> rfl
      · rfl
      · cases r <;> first | rfl | cases h)
  have wiped : clear.Exec complete seeded ((tape (num σ)).length+2) := by
    apply Block.clear_exec numberPort (a := tape (num σ))
    · simp [complete, replace]
    · simpa [seeded, seedReplace, replace, numberPort, phasePort] using numberEmpty
    · intro i h; simp [complete, replace, h]
  exact ⟨_, (((copy.seq go).seq got).seq linked).seq wiped⟩

end MainCofinalNoiseMountCm

#print axioms MainCofinalNoiseMountCm.run
