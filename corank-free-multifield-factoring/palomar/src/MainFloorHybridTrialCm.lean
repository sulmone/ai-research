module

public import MainResidentRunCm
public import RetimedMainFloorOrdinaryCm

public section

/-! Classify the resident Main request on its physical port. Ordinary
floor contexts carry the entered prime and use the exact terminal
report reader, while the other requests use the private reader. -/
noncomputable section
namespace MainFloorHybridTrialCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (frame state width)
open BitTape.Private.Entry (Setting)
open BitTape.Private.Source (Ticket)
open BitTape.Trial.Auxiliary (runner context)
open MainSettledSettingCm (accessor)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open BitYSource.Rank (Request)
open FifthRecursiveSourceTransaction (Result)
open SmallFactorStreamedTrials (Input)

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

private def selectBody : T :=
  let terminal := T.arg.fst.fst.snd
  .mk .arg (T.branch terminal (.literal (.bit false)) (.literal (.bit true)))

def select : T := .pair selectBody .nil

@[expose] def arm := Order.Control.one (fun (_ : View Pair.Port Cell) i =>
  if i = .second then Cmd.push (Cell.bit true) else Cmd.stay)

def floorRunner := runner (Setting.form accessor) ScreenReport.block
def privateRunner := Setting.controller accessor ScreenReport.block

private def active (v : View Pair.Port Cell) := (v .second).isSome
private def ordinary := arm.draw.seq privateRunner
def block := (TreeIO.body select).draw.seq (Draw.Block.choose active floorRunner ordinary)

def overhead (req : T) (terminal : Bool) :=
  TreeIO.bill select req req terminal 20 + (if terminal then 3 else 5)

@[expose] def isMarked : T → Bool
  | .nil => false
  | .pair _ _ => true

theorem classified (req : T) (terminal : Bool) (mark : isMarked req.left.left.right = terminal) :
    Call select req (.pair req (.bit terminal)) 20 := by
  apply Call.body
  let ρ := frame selectBody req .nil
  have x : Within .arg ρ req 2 := .arg
  have flag := x.fst.fst.snd
  cases found : req.left.left.right with
  | nil =>
    rw [found] at flag
    have no : terminal = false := by simpa [found,isMarked] using mark.symm
    rw [no]
    change Within selectBody ρ (.pair req (.bit false)) 20
    exact (x.mk (flag.no (b:=T.literal (.bit true)) (Within.literal (y:=T.bit false)))).mono (by decide)
  | pair a b =>
    rw [found] at flag
    have yes : terminal = true := by simpa [found,isMarked] using mark.symm
    rw [yes]
    change Within selectBody ρ (.pair req (.bit true)) 20
    exact (x.mk (flag.yes (a:=T.literal (.bit false)) (Within.literal (y:=T.bit true)))).mono (by decide)

private theorem armed (req : T) : arm.Exec (state req false) (state req true) 1 := by
  apply Order.Control.exec
  intro i
  cases i <;> rfl

variable {N : ℕ} {ctx : T} {r : Request N} {once : Input (Result N Unit)} {R A P R' A' P' : ℕ}

theorem from_private {mode : Bool}
    (mark : isMarked (Trial.request ctx r).left.left.right = false)
    (original : Ticket privateRunner ctx r mode once R A P)
    (pay : overhead (Trial.request ctx r) false + R ≤ R') (reports : A≤A') (room : P≤P') :
    Ticket block ctx r mode once R' A' P' := by
  intro bits tail z hit
  obtain ⟨p, used, rest, suffix, checked, labels, fit, eval⟩ := original hit
  have flag := (TreeIO.one (classified (Trial.request ctx r) false mark)).draw
  have start := (armed (Trial.request ctx r)).draw.seq eval
  rw [List.nil_append] at start
  have picked := Draw.Block.choose_no (P:=floorRunner)
    (show active (peek (state (Trial.request ctx r) false)) = false from rfl) start
  have both := flag.seq picked
  rw [List.nil_append] at both
  have spend : BitYSource.Frame.expense A 0 (some (z,tail)) ≤
      BitYSource.Frame.expense A' 0 (some (z,tail)) := by
    simp only [BitYSource.Frame.expense, Nat.mul_zero, Nat.add_zero]
    exact Nat.mul_le_mul_left _ reports
  refine ⟨p,used,rest,suffix,checked,labels,fit.trans room,?_⟩
  exact both.mono (by simp [overhead] at pay; omega)

theorem from_floor
    (mark : isMarked (Trial.request ctx r).left.left.right = true)
    (original : Ticket floorRunner ctx r false once R A P)
    (pay : overhead (Trial.request ctx r) true + R ≤ R') (reports : A≤A') (room : P≤P') :
    Ticket block ctx r false once R' A' P' := by
  intro bits tail z hit
  obtain ⟨p, used, rest, suffix, checked, labels, fit, eval⟩ := original hit
  have flag := (TreeIO.one (classified (Trial.request ctx r) true mark)).draw
  have picked := Draw.Block.choose_yes (D:=ordinary)
    (show active (peek (state (Trial.request ctx r) true)) = true from rfl) eval
  have both := flag.seq picked
  rw [List.nil_append] at both
  have spend : BitYSource.Frame.expense A 0 (some (z,tail)) ≤
      BitYSource.Frame.expense A' 0 (some (z,tail)) := by
    simp only [BitYSource.Frame.expense, Nat.mul_zero, Nat.add_zero]
    exact Nat.mul_le_mul_left _ reports
  refine ⟨p,used,rest,suffix,checked,labels,fit.trans room,?_⟩
  exact both.mono (by simp [overhead] at pay; omega)

end MainFloorHybridTrialCm

#print axioms MainFloorHybridTrialCm.from_floor
