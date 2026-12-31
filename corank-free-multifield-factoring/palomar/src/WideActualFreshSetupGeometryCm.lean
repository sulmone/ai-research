/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideLiteralFreshSeedWidthCm
public import FreshSetupPacketCm
public import Batteries.Tactic.OpenPrivate
import all WideLiteralFreshSeedWidthCm
import all FreshSetupPacketCm

public section

/-! The original setup packet uses the concrete reached seed. Account
for its full geometry tape, including the retained captured program. -/
noncomputable section
namespace WideActualFreshSetupGeometryCm

open Filter BitTape BitXCode BitYCost BitYBackend
open TreeIO (width)
open BitYBaseCalls (Coefficients initBody)
open BitYSeed (unary_count fast_auxScale)
open BitYArithmetic (powCost)
open WideLiteralFreshSeedCm (actual)
open FreshSetupPacketCm (input payload visits)
open private body finish from FreshSetupPacketCm
open private pair fixed numeral frame_rate from WideLiteralFreshSeedWidthCm

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 5300000

def closure (N n height : ℕ) := T.pair (.lam initBody) (FreshSeedMountCm.config n (actual N n height))

theorem build (N n M fields : ℕ) : Coefficients N n (actual N n M) ∧
    Call FreshSetupPacketCm.program (input N n M fields)
      (.pair (payload N n M fields (closure N n M)) (.bit false)) (visits N n) := by
  obtain ⟨valid,computed⟩ := WideLiteralFreshSeedCm.build N n M
  refine ⟨valid,?_⟩
  apply Call.body
  let ρ := TreeIO.frame body (input N n M fields) .nil
  have a : Within .arg ρ (input N n M fields) 2 := Within.arg
  have inSeed := a.left.mk (a.right.left.mk a.right.right.left)
  have seeded := computed.run Within.literal inSeed
  let u := closure N n M
  let ctx := TreeIO.frame finish (.pair u (.bit false)) ρ
  have old : Within T.outer.fst ctx (input N n M fields) 4 := Within.outer.left
  have deg := old.right.left
  have access := old.left
  have sigma := unary_count fast_auxScale access
  rw [BitNumericalSetupCursor.auxScale_eq] at sigma
  have size := BitYPre.size_apply access
  have p3 := BitYPre.pow_apply size (Within.literal (y := num 3))
  have p2 := BitYPre.pow_apply size (Within.literal (y := num 2))
  have p24 := BitYPre.pow_apply size (Within.literal (y := num 24))
  have raised := BitYSeedBuild.offset_cost deg
  have closure : Within T.arg.fst ctx u 3 := Within.arg.left
  have config := ((sigma.mk size).mk p24).mk
    (raised.mk (access.mk (deg.mk closure)))
  have h := access.mk (old.right.right.left.mk (p3.mk p2))
  have addr := (Within.literal (y := .bits [])).mk h
  have finalized : Within finish ctx (.pair (payload N n M fields u) (.bit false)) _ :=
    ((addr.mk (config.mk old.right.right.right)).mk Within.literal)
  exact (Within.app Within.lam seeded finalized).mono (by unfold visits; omega)

theorem exec (N n M fields : ℕ) : Coefficients N n (actual N n M) ∧
    FreshSetupPacketCm.block.Exec (TreeIO.state (input N n M fields) true)
      (TreeIO.state (payload N n M fields (closure N n M)) false)
      (TreeIO.bill FreshSetupPacketCm.program (input N n M fields)
        (payload N n M fields (closure N n M)) false (visits N n)) := by
  obtain ⟨good,ran⟩ := build N n M fields
  exact ⟨good,TreeIO.one ran⟩

private theorem noise_bits {X : ℕ → Type} : Rate (X:=X) 0 (fun N _=>(SharedRootDrawCm.noise N).size) := by
  apply ((Rate.bits (X:=X)).add (Rate.c 1)).mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N positive
  intro _
  have one : (1:ℝ) ≤ N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr positive)
  have lower : (0:ℝ) ≤ N.size := Nat.cast_nonneg _
  have ceil : ⌈Real.sqrt (N.size:ℝ)⌉₊ ≤ N.size := Nat.ceil_le.mpr
    (Real.sqrt_le_iff.mpr ⟨lower,le_self_pow₀ one (by decide : (2:ℕ)≠0)⟩)
  simpa only [SharedRootDrawCm.noise,AuxiliaryPrintedScales.noise,Nat.size_pow] using Nat.add_le_add_right ceil 1

theorem rate {X : ℕ → Type} {n M : Cost X} (degree : Rate 0 n) (height : Rate 0 (fun N x=>(M N x).size)) :
    Rate 0 (fun N x=>width (payload N (n N x) (M N x) 1 (closure N (n N x) (M N x)))) := by
  let c := Rate.c (X:=X)
  have Nbits := Rate.bits (X:=X)
  have number := numeral Nbits
  have deg := numeral degree.size
  have count := numeral ((degree.add (c 2)).size)
  have level := numeral height
  have seed := WideLiteralFreshSeedWidthCm.actual_rate degree height
  have zero := fixed (X:=X) .nil
  have config := frame_rate .nil zero (frame_rate .nil seed (frame_rate .nil zero
    (frame_rate .nil zero (frame_rate .nil deg zero))))
  have installed := pair (fixed (.lam initBody)) config
  have settings := pair (pair (numeral noise_bits) (numeral Nbits.size)) (numeral (Nbits.pow 24).size)
  have addressed := pair settings (pair count (pair number (pair deg installed)))
  have header := pair number (pair level (pair (numeral (Nbits.pow 3).size) (numeral (Nbits.pow 2).size)))
  exact pair (pair (fixed (.bits [])) header) (pair addressed (fixed (num 1)))

end WideActualFreshSetupGeometryCm

#print axioms WideActualFreshSetupGeometryCm.build
#print axioms WideActualFreshSetupGeometryCm.exec
#print axioms WideActualFreshSetupGeometryCm.rate
