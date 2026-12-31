module

public import BandArchiveRationalParityCm
public import BitYReconstructEntry
public import BitYRetainSigned
import all BitYReconstructEntry
import all BitYRetainSigned

@[expose] public section

/-! Emit the signed rational correction from the actual archive.
The stored rational report stays divided on the ordinary source path. -/
noncomputable section
namespace SignedArchiveCorrectionCm

open BitTape BitXCode BitYCost
open BitYFeasible (Fast Small Num)
open BitYPrivate (listTree)
open FifthSignedSourceWord (RationalKey correction)
open LiteralPublicRational (Entry)
open BitYReconstruct (entryTree keyTree)
open BandArchiveRationalParityCm (Archive)

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

def atom (a : Archive) : MainInternalRequestLoop.Atom :=
  ⟨a.parent, a.point, a.rational.factors, a.algebraic.factors⟩

def entries (a : Archive) : List Entry := correction a.field (atom a)

def room (a : Archive) :=
  (BitFlagScan.walk BitFlagScan.pair a.rational.factors).bits + a.field.size + 1

private theorem factInput : BitYFlag.Factors Archive.tree room (fun a => a.rational.factors) :=
  ⟨fun a => by unfold room; omega, _, (Fast.input (e := Archive.tree) (w := room)).right.left,
    fun a => BitYPrivate.factors_repr a.rational.factors⟩

private theorem fieldInput : Num Archive.tree room Archive.field :=
  ⟨Small.scale.mono (fun a => by unfold room; omega), (Fast.input (e := Archive.tree) (w := room)).left.left⟩

private theorem denominator :
    Fast Archive.tree room (fun a => entryTree (.denominator a.field, 1)) := by
  have key := (Fast.const (.tag 2)).pair fieldInput.fast
  have id := BitYFlag.pairing (.const 2) fieldInput
  exact id.fast.pair (key.pair (.const (integer 1)))

private theorem primes :
    BitYFlag.Block Archive.tree room
      (fun a => a.rational.factors.map (fun pe => entryTree (.prime pe.1, -(pe.2 : ℤ)))) := by
  have numbers := BitYFlag.factors factInput
  have key := (Fast.const (.tag 1)).pair numbers.1.fast
  have id := BitYFlag.pairing (.const 1) numbers.1
  have signed := BitYGauss.negated (BitYMetadata.cast numbers.2)
  exact BitYFlag.Block.map factInput.seq (fun _ pe => entryTree (.prime pe.1, -(pe.2 : ℤ)))
    (id.fast.pair (key.pair signed.fast))

theorem fast : Fast Archive.tree room (fun a => listTree entryTree (entries a)) := by
  have pack_eq (xs : List Entry) :
      BitYProbeCount.packList (xs.map entryTree) = listTree entryTree xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change T.pair (entryTree x) (BitYProbeCount.packList (xs.map entryTree)) =
        T.pair (entryTree x) (listTree entryTree xs)
      rw [ih]
  rw [show (fun a : Archive => listTree entryTree (entries a)) =
      (fun a : Archive => BitYProbeCount.packList ((entries a).map entryTree)) from
    funext fun a => (pack_eq (entries a)).symm]
  have data := BitYFlag.Block.cons (Fast.const (entryTree (.sign, 1))) (BitYFlag.Block.cons denominator primes)
  simpa only [entries, correction, atom, List.map_cons, List.map_map, Function.comp_def] using data.fast

def program : T := .pair (.mk (BitYSeed.body fast) (.literal (.bit true))) .nil

def visits (a : Archive) := (room a + 2) ^ BitYSeed.exp fast + 2

theorem physical (a : Archive) :
    (TreeIO.body program).Exec (TreeIO.state a.tree true)
      (TreeIO.state (listTree entryTree (entries a)) true)
      (TreeIO.bill program a.tree (listTree entryTree (entries a)) true (visits a)) := by
  apply TreeIO.one
  apply Call.body
  exact ((BitYSeed.priced fast a _).mk Within.literal)

end SignedArchiveCorrectionCm

#print axioms SignedArchiveCorrectionCm.physical
