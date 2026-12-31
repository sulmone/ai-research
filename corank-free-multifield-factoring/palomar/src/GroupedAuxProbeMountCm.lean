/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GroupedAuxPoolCm
public import FreshAuxProbeMountCm
public import Batteries.Tactic.OpenPrivate
import all FreshAuxProbeMountCm

public section

/-! Feed the output of the grouped sampler into the same compact probe.
The group counter and the per-address count use distinct physical tapes. -/
noncomputable section
namespace GroupedAuxProbeMountCm

open BitTape
open ExpandedRadixRecoveryCm (injection overlay overlay_at drawSub)
open FreshAuxProbeMountCm (Base poolPort source seed count archive probe)
open private poolPort_inj from FreshAuxProbeMountCm

set_option maxRecDepth 29000
set_option maxHeartbeats 3700000

abbrev Tape := FreshAuxProbeMountCm.Tape ⊕ Unit

@[expose] def groupPort : GroupedAuxPoolCm.Tape → Tape := Sum.map poolPort id
@[expose] def basePort (i : Base) : Tape := .inl (.inl i)

private theorem groupPort_inj : Function.Injective groupPort := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (poolPort_inj (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)

private def groups := injection groupPort groupPort_inj
@[expose] def base := injection basePort (fun _ _ h => Sum.inl.inj (Sum.inl.inj h))

@[expose] def start (m : Store Base Cell) (size : ℕ) : Store Tape Cell :=
  Sum.elim (FreshAuxProbeMountCm.start m) (fun _ => Arena.tally size)

def drawFields := groups.drawSub GroupedAuxPoolCm.block
@[expose] def present (v : View Tape Cell) := (v (basePort archive)).isSome
private def noRows := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw
def block := drawFields.seq (Draw.Block.choose present (base.drawSub probe) noRows)

def fieldState (m : Store Base Cell) (h config final : List Cell) (size : ℕ) : Store Tape Cell :=
  overlay groups (start m size) (GroupedAuxPoolCm.store (FreshAuxPoolCm.idle h config 0 final) size)

theorem fields (m : Store Base Cell) {h config : List Cell} {n size : ℕ}
    {previous final : List Cell} {w : Stream} {coins : List Bool} {work : ℕ}
    (readyHeader : m source = h) (readySeed : m seed = config)
    (readyCount : m count = Arena.tally n) (readyArchive : m archive = previous)
    (trace : GroupedAuxPoolCm.Trace h config size n previous final w coins work) :
    let out := fieldState m h config final size
    drawFields.Exec (start m size) out coins (work+1) ∧ Draw.Covers w 0 coins ∧
      out (basePort archive) = final ∧ out (basePort count) = [] := by
  intro out
  obtain ⟨reached, fair⟩ := GroupedAuxPoolCm.reached trace
  have mounted := drawSub groups groupPort (fun _ => rfl) (m := start m size) reached (by
    rintro ((_ | (b | b)) | _)
    · rfl
    · cases b
      · exact readyHeader.symm
      · exact readySeed.symm
    · cases b
      · exact readyCount.symm
      · exact readyArchive.symm
    · rfl)
  exact ⟨mounted, fair,
    overlay_at groups (start m size) _ (i := .inl FreshAuxPoolCm.ledger) rfl,
    overlay_at groups (start m size) _ (i := .inl FreshAuxPoolCm.counter) rfl⟩

theorem continued (m : Store Base Cell) {h config : List Cell} {n size : ℕ}
    {previous final : List Cell} {w : Stream} {fieldCoins probeCoins : List Bool}
    {fieldWork probeWork : ℕ} {after : Store Base Cell}
    (readyHeader : m source = h) (readySeed : m seed = config)
    (readyCount : m count = Arena.tally n) (readyArchive : m archive = previous)
    (trace : GroupedAuxPoolCm.Trace h config size n previous final w fieldCoins fieldWork)
    (presentRows : final ≠ [])
    (probed : probe.Exec (fun i => fieldState m h config final size (basePort i)) after probeCoins probeWork)
    (fresh : Draw.Covers (Fair.drop fieldCoins.length w) 0 probeCoins) :
    let reached := fieldState m h config final size
    let settled := overlay base reached after
    block.Exec (start m size) settled (fieldCoins ++ probeCoins) (fieldWork+1+1+(probeWork+2)) ∧
      Draw.Covers w 0 (fieldCoins ++ probeCoins) ∧
      ∀ i, settled (basePort i) = after i := by
  intro reached settled
  obtain ⟨built, covered, arch, _⟩ := fields m readyHeader readySeed readyCount readyArchive trace
  have ready : present (peek reached) = true := by
    change (reached (basePort archive)).head?.isSome = true
    have saved : reached (basePort archive) = final := arch
    rw [saved]
    cases final with
    | nil => exact (presentRows rfl).elim
    | cons a rest => rfl
  have step := drawSub base basePort (fun _ => rfl) (m := reached) probed (fun _ => rfl)
  have tail : Draw.Covers w (0+fieldCoins.length) probeCoins := by
    simpa only [Nat.zero_add, Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp fresh)
  exact ⟨built.seq (Draw.Block.choose_yes (D := noRows) (cond := present) ready step),
    Draw.covers_append.mpr ⟨covered, tail⟩, fun i => overlay_at base reached after (i := i) rfl⟩

end GroupedAuxProbeMountCm

#print axioms GroupedAuxProbeMountCm.fields

#print axioms GroupedAuxProbeMountCm.continued
