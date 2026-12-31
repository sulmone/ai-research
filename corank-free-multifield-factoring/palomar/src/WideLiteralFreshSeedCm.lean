/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshSeedMountCm
public import Batteries.Tactic.OpenPrivate
import all FreshSeedMountCm

public section

/-! The exact tree retained by the existing fresh seed builder. The
capture lists retain their actual original evaluator environments. -/
noncomputable section
namespace WideLiteralFreshSeedCm

open BitXCode BitYCost BitTape
open TreeIO (frame)
open BitYSeedBuild (makeSeed offset offset_cost ix proofSlots binary z)
open BitYBaseCalls (Coefficients c e initBody seed)
open BitYBinary (wordCode word_counted)
open BitYBinaryPoly (compiled)
open BitOrderedBinarySeed (word)
open private body closureBody frame_run from FreshSeedMountCm

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 7400000

@[expose] def fixCode : T := .app (.lam BitYSeedBuild.base) (.lam e)
@[expose] def wordClosureCode : T := .app (.lam fixCode) (.app wordCode (offset (ix 5)))
@[expose] def digitCode : T := .app (.lam wordClosureCode) (.lam c)
@[expose] def entryCode : T := .app (.lam digitCode) (.app (.app binary (offset (ix 3))) z)
@[expose] def binaryCode : T := .mk (.app (.lam BitYBinaryPoly.build) (.app wordCode (ix 1))) proofSlots

@[expose] def seedEnv (N n height : ℕ) (ρ : T) :=
  frame entryCode .nil (frame (.lam entryCode) .nil
    (frame (.lam (.lam entryCode)) (num height) (frame (.lam (.lam (.lam entryCode))) (num n)
      (frame (.lam (.lam (.lam (.lam entryCode)))) (num N) ρ))))

@[expose] def image (n : ℕ) (ρ : T) :=
  BitYBinaryPoly.image (word (n+2)) (frame binaryCode .nil (frame (.lam binaryCode) (num (n+2)) ρ))

@[expose] def digitEnv (n : ℕ) (ρ : T) :=
  frame digitCode (.pair (image n ρ) (.pair .nil (.pair .nil (.pair .nil .nil)))) ρ

@[expose] def digitClosure (n : ℕ) (ρ : T) := T.pair c (digitEnv n ρ)
@[expose] def wordEnv (n : ℕ) (ρ : T) := frame wordClosureCode (digitClosure n ρ) (digitEnv n ρ)
@[expose] def fixClosure (n : ℕ) (ρ : T) := T.pair e (frame fixCode (BitYBinary.enc (word (n+2))) (wordEnv n ρ))

@[expose] def built (N n height : ℕ) (ρ : T) :=
  let gamma := seedEnv N n height ρ
  T.pair (image n gamma) (.pair .nil (.pair .nil (.pair .nil
    (.pair (.pair (digitClosure n gamma) (.pair (fixClosure n gamma) (.pair .nil .nil))) .nil))))

def capture (N n height : ℕ) := frame body (FreshSeedMountCm.input N n height) .nil

def actual (N n height : ℕ) := built N n height (capture N n height)

theorem seed_counted {N n height : ℕ} {a b d ρ : T} {i j k : ℕ}
    (hn : Within a ρ (num N) i) (degree : Within b ρ (num n) j) (h : Within d ρ (num height) k) :
    Within (makeSeed c e a b d) ρ (built N n height ρ) (i+j+k+BitYSeedBuild.price (n+2)) := by
  have executed := within_eval% (makeSeed c e a b d) at ρ using
    [hn,degree,h,@offset_cost,@word_counted,@compiled]
  have fits := BitYSeedBuild.charge_mono (BitYBinary.bounded (n+2))
  exact executed.mono (by unfold BitYSeedBuild.price; omega)

theorem build (N n height : ℕ) : Coefficients N n (actual N n height) ∧
    Call FreshSeedMountCm.program (FreshSeedMountCm.input N n height)
      (.pair (.pair (.lam initBody) (FreshSeedMountCm.config n (actual N n height))) (.bit false))
      (FreshSeedMountCm.visits n) := by
  let ρ := capture N n height
  have a : Within .arg ρ (FreshSeedMountCm.input N n height) 2 := Within.arg
  have actualSeed := seed_counted a.left a.right.left a.right.right
  obtain ⟨found,previous,good⟩ := seed a.left a.right.left a.right.right
  have eq := BitYProbeCount.evaluation_unique actualSeed.value previous.value
  have fixed : Coefficients N n (actual N n height) :=
    (show Coefficients N n (built N n height ρ) from eq.symm ▸ good)
  let ctx := frame closureBody (actual N n height) ρ
  have h : Within T.outer.fst.snd.fst ctx (num n) 6 := Within.outer.left.right.left
  have resident : Within .arg ctx (actual N n height) 2 := Within.arg
  have empty : Within (.literal .nil) ctx .nil 1 := Within.literal
  have put := frame_run empty (frame_run resident (frame_run empty (frame_run empty (frame_run h empty))))
  have registered : Within closureBody ctx
      (.pair (.pair (.lam initBody) (FreshSeedMountCm.config n (actual N n height))) (.bit false)) _ :=
    (Within.literal.mk put).mk Within.literal
  exact ⟨fixed,Call.body ((Within.app Within.lam actualSeed registered).mono (by unfold FreshSeedMountCm.visits; omega))⟩

end WideLiteralFreshSeedCm

#print axioms WideLiteralFreshSeedCm.seed_counted
#print axioms WideLiteralFreshSeedCm.build
