module

public import FreshSeedMountCm
public import AddressPoolCm
public import BitYGaussianPrice
import all BitYGaussianPrice

public section

/-! Compute the fresh address input, the retained coefficient seed,
and the field counter from the scheduled numerical tuple. -/
noncomputable section
namespace FreshSetupPacketCm

open BitTape BitXCode BitYCost
open BitYBaseCalls (Coefficients initBody)
open BitYSeed (unary unary_count fast_auxScale)
open BitYArithmetic (powCost)

set_option maxHeartbeats 3400000
set_option maxRecDepth 30000

@[expose] def input (N n M fields : ℕ) :=
  T.pair (num N) (.pair (num n) (.pair (num M) (num fields)))

@[expose] def payload (N n M fields : ℕ) (u : T) :=
  T.pair (ScanReader.buffer (FreshAddressTapeCm.header N M) [])
    (.pair (AddressPoolCm.seed N n u) (num fields))

private def seedArg :=
  T.mk T.arg.fst (.mk T.arg.snd.fst T.arg.snd.snd.fst)

private def finish : T :=
  let old := T.outer.fst
  let N := old.fst
  let n := old.snd.fst
  let M := old.snd.snd.fst
  let fields := old.snd.snd.snd
  let size := T.app sizeCode N
  let pow (m : ℕ) := T.app (.app powCode size) (.literal (num m))
  let noise := T.app (unary fast_auxScale) N
  let seed := T.mk (.mk (.mk noise size) (pow 24))
    (.mk (BitYSeedBuild.offset n) (.mk N (.mk n T.arg.fst)))
  let header := T.mk N (.mk M (.mk (pow 3) (pow 2)))
  let address := T.mk (.literal (.bits [])) header
  .mk (.mk address (.mk seed fields)) (.literal (.bit false))

private def body : T :=
  .app (.lam finish) (.app (.literal FreshSeedMountCm.program) seedArg)

def program : T := .pair body .nil
def block := TreeIO.body program

@[expose] def visits (N n : ℕ) :=
  FreshSeedMountCm.visits n + (N.size + 2) ^ BitYSeed.exp fast_auxScale +
    powCost N.size 24 + powCost N.size 3 + powCost N.size 2 +
    160 * N.size + 15 * (n + 2).size + 500

theorem build (N n M fields : ℕ) :
    ∃ built, Coefficients N n built ∧
      Call program (input N n M fields)
        (.pair (payload N n M fields (.pair (.lam initBody) (FreshSeedMountCm.config n built)))
          (.bit false)) (visits N n) := by
  obtain ⟨built, valid, computed⟩ := FreshSeedMountCm.build N n M
  refine ⟨built, valid, ?_⟩
  apply Call.body
  let ρ := TreeIO.frame body (input N n M fields) .nil
  have a : Within .arg ρ (input N n M fields) 2 := Within.arg
  have inSeed := a.left.mk (a.right.left.mk a.right.right.left)
  have seeded := computed.run Within.literal inSeed
  let u := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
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

theorem exec (N n M fields : ℕ) :
    ∃ built, Coefficients N n built ∧
      let result := payload N n M fields (.pair (.lam initBody) (FreshSeedMountCm.config n built))
      block.Exec (TreeIO.state (input N n M fields) true) (TreeIO.state result false)
        (TreeIO.bill program (input N n M fields) result false (visits N n)) := by
  obtain ⟨built, proof, run⟩ := build N n M fields
  exact ⟨built, proof, TreeIO.one run⟩

end FreshSetupPacketCm

#print axioms FreshSetupPacketCm.exec
