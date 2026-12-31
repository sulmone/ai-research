/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalCRTResidentContextsCm
import all ResidentAcceptedFamilyCm
import all CofinalCRTResidentContextsCm
import all CappedPrivateFirstBandCm
import all CompactSourceTemplateCm
import all LedgerSelectedRowsCm
import all ReachedSignedViewRowCm

public section

/-! Read modulus and family width from the native descriptors on tape.
The CRT arithmetic parameter is the original modulus bit length. -/
noncomputable section
namespace CofinalMeasuredMixedInputsCm

open BitTape BitXCode BitYCost
open TreeIO (tape state)

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8300000

private def countBody : T := .branch .arg (.literal (num 0))
  (T.app succCode (T.app .self T.arg.snd))

@[expose] def countFee : ℕ→ℕ
  | 0=>6
  | n+1=>countFee n+15*n.size+24

private theorem count_run {A : Type} {R : Rel A} {xs : List A} {r : T}
    (actual : RL R xs r) (rho : T) :
    Within countBody (TreeIO.frame countBody r rho) (num xs.length) (countFee xs.length) := by
  induction xs generalizing r with
  | nil =>
    have empty : r=.nil := actual
    subst r
    exact (Within.arg.no Within.literal).mono (by simp only [countFee, List.length_nil]; decide)
  | cons a rest ih =>
    obtain ⟨v,tail,rfl,_,kept⟩ := actual
    let env := TreeIO.frame countBody (.pair v tail) rho
    have read : Within .arg env (.pair v tail) 2 := .arg
    have later := Within.app Within.self read.right (ih kept)
    exact (read.yes (BitYPre.succ_apply later)).mono (by simp only [countFee,List.length_cons]; omega)

@[expose] def input (a b c main wide narrow : T) : T :=
  .pair a (.pair b (.pair c (MixedProbeBooksCm.input main wide narrow)))

private def body : T :=
  let a := T.arg.fst
  let c := T.arg.snd.snd.fst
  let N := a.fst.snd.fst
  let rows := c.fst.snd.snd.snd.snd
  let count := T.app succCode (T.app (.lam countBody) rows)
  let args := N.mk ((T.app sizeCode N).mk (count.mk T.arg))
  .app (.literal CofinalCRTResidentContextsCm.program) args

def program : T := .pair body .nil
def block := TreeIO.body program

theorem counted {n : ℕ} {xs : List (RoughInitializedSetupPacket.Accepted n)} {rowTree : T}
    (N n₀ : ℕ) (r₀ init₀ init : T) (actual : RL (BitYSetup.PricedRow n (BitYProbeCount.access (n+3)+20)) xs rowTree)
    (b main wide narrow : T) :
    let a := ResidentAcceptedFamilyCm.output N n₀ r₀ init₀
    let c := ResidentAcceptedFamilyCm.output N n rowTree init
    let f := CofinalCRTResidentContextsCm.family a b c main wide narrow
    Call program (input a b c main wide narrow)
      (.pair (CofinalCRTResidentContextsCm.output N N.size (xs.length+1) f) (.bit false))
      (countFee xs.length+15*xs.length.size+38*N.size+460) := by
  intro a c f
  apply Call.body
  let env := TreeIO.frame body (input a b c main wide narrow) .nil
  have data : Within .arg env (input a b c main wide narrow) 2 := .arg
  have mod : Within T.arg.fst.fst.snd.fst env (num N) 6 := data.left.left.right.left
  have rows : Within T.arg.snd.snd.fst.fst.snd.snd.snd.snd env rowTree 10 :=
    data.right.right.left.left.right.right.right.right
  have count := Within.app Within.lam rows (count_run actual env)
  have k := BitYPre.succ_apply count
  have ⟨_, hmod, mod_counted⟩ := mod
  obtain ⟨cs, hcs, ec⟩ := BitYArithmetic.size_counted mod_counted
  have sized : Within (.app BitXCode.sizeCode T.arg.fst.fst.snd.fst) env (num N.size) (6 + 38 * N.size + 40) :=
    ⟨cs, by omega, ec⟩
  have args := mod.mk (sized.mk (k.mk data))
  have run := (CofinalCRTResidentContextsCm.counted N N.size (xs.length+1) a b c main wide narrow).run Within.literal args
  exact run.mono (by omega)

theorem reached {n : ℕ} {xs : List (RoughInitializedSetupPacket.Accepted n)} {rowTree : T}
    (N n₀ : ℕ) (r₀ init₀ init : T) (actual : RL (BitYSetup.PricedRow n (BitYProbeCount.access (n+3)+20)) xs rowTree)
    (b main wide narrow : T) :
    let a := ResidentAcceptedFamilyCm.output N n₀ r₀ init₀
    let c := ResidentAcceptedFamilyCm.output N n rowTree init
    let f := CofinalCRTResidentContextsCm.family a b c main wide narrow
    let i := input a b c main wide narrow
    let o := CofinalCRTResidentContextsCm.output N N.size (xs.length+1) f
    block.Exec (state i true) (state o false)
      (TreeIO.bill program i o false (countFee xs.length+15*xs.length.size+38*N.size+460)) :=
  TreeIO.one (counted N n₀ r₀ init₀ init actual b main wide narrow)

end CofinalMeasuredMixedInputsCm

#print axioms CofinalMeasuredMixedInputsCm.reached
