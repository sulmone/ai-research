module

public import ScheduledThresholdCm
public import BitYBaseLayout
public import BitYFixedCall
public import BitTapeTreeStep
import all BitYBaseLayout
import all BitYFixedCall
import all BitTapeTreeStep

public section

/-! Prepare Brown's numeric base closure at the new degree and height.
This initialization consumes no random bits. -/
noncomputable section
namespace FreshSeedMountCm

open BitTape BitXCode BitYCost BitYBaseCalls
open BitYSetup.Field (InitR baseForm)

@[expose] def input (N n height : ℕ) := T.pair (num N) (.pair (num n) (num height))

private def frame (v tail : T) := T.pair v (.pair .nil tail)

def config (n : ℕ) (built : T) :=
  frame .nil (frame built (frame .nil (frame .nil (frame (num n) .nil))))

private def frameCode (v tail : T) := T.mk v (.mk (.literal .nil) tail)

private def closureBody : T :=
  let null := T.literal .nil
  let degree := T.outer.fst.snd.fst
  let γ := frameCode null (frameCode .arg (frameCode null (frameCode null (frameCode degree null))))
  .mk (.mk (.literal (.lam initBody)) γ) (.literal (.bit false))

private def body : T :=
  .app (.lam closureBody)
    (BitYSeedBuild.makeSeed c e T.arg.fst T.arg.snd.fst T.arg.snd.snd)

def program := T.pair body .nil

def block := TreeIO.body program

@[expose] def visits (n : ℕ) := BitYSeedBuild.price (n + 2) + 100

private theorem frame_run {p q v w ρ : T} {a b : ℕ}
    (left : Within p ρ v a) (right : Within q ρ w b) :
    Within (frameCode p q) ρ (frame v w) (a + b + 3) :=
  (left.mk (Within.literal.mk right)).mono (by omega)

theorem build (N n height : ℕ) :
    ∃ built, Coefficients N n built ∧
      Call program (input N n height) (.pair (.pair (.lam initBody) (config n built)) (.bit false))
        (visits n) := by
  let ρ := TreeIO.frame body (input N n height) .nil
  have a : Within .arg ρ (input N n height) 2 := Within.arg
  obtain ⟨built, seedRun, good⟩ := seed a.left a.right.left a.right.right
  let ctx := TreeIO.frame closureBody built ρ
  have h : Within T.outer.fst.snd.fst ctx (num n) 6 := Within.outer.left.right.left
  have resident : Within .arg ctx built 2 := Within.arg
  have empty : Within (.literal .nil) ctx .nil 1 := Within.literal
  have put := frame_run empty (frame_run resident (frame_run empty (frame_run empty (frame_run h empty))))
  have registered : Within closureBody ctx
      (.pair (.pair (.lam initBody) (config n built)) (.bit false)) _ :=
    (Within.literal.mk put).mk Within.literal
  exact ⟨built, good, Call.body ((Within.app Within.lam seedRun registered).mono (by unfold visits; omega))⟩

theorem callbacks {N n : ℕ} {built : T} (seed : Coefficients N n built) (Q r : ℕ) :
    let u := T.pair (.lam initBody) (config n built)
    InitR n (baseForm N n) u ∧ ∃ first final,
      Call u (num Q) first 1 ∧ Call first (num r) final (initCost N n Q r) ∧
      ∀ i, Call final (num i.val) (integer (baseForm N n Q r i)) (fee N n Q r + 60) := by
  refine ⟨init_realizes seed rfl rfl, ?_⟩
  obtain ⟨m, γ, η, ν, left, right⟩ := init_counted seed (ρ := config n built) rfl rfl Q r
  exact ⟨m, _, left, right, fixed N n Q r γ η ν _⟩

theorem exec (N n height : ℕ) :
    ∃ built, Coefficients N n built ∧
      let result := T.pair (.lam initBody) (config n built)
      block.Exec (TreeIO.state (input N n height) true) (TreeIO.state result false)
        (TreeIO.bill program (input N n height) result false (visits n)) := by
  obtain ⟨built, good, run⟩ := build N n height
  exact ⟨built, good, TreeIO.one run⟩

end FreshSeedMountCm

#print axioms FreshSeedMountCm.exec
#print axioms FreshSeedMountCm.callbacks
