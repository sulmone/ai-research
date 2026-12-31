/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshAuxPoolCm
public import FreshSetupPhaseCm
public import ExpandedRadixRecoveryCm
public import BitTapeModMount
public import Batteries.Tactic.OpenPrivate
import all FreshSetupPhaseCm
import all BitTapeModMount

public section

/-! Use the fresh auxiliary pool in the existing compact probe stage.
The physical header, seed, count and archive occupy the original ports.
Before running the compact probe archive, wrap the retained `AddressPoolCm.seed`
into `ScanReader.buffer (SharedSlotTapeCm.header N n 0 0 u) []` so downstream
readers of `CompactSourcePlanCm.headerPort` observe the standard saved-header
layout on both Wide and GroupedAux stores. -/
noncomputable section
namespace FreshAuxProbeMountCm

open BitTape BitXCode BitYCost
open ExpandedRadixRecoveryCm (injection overlay overlay_at drawSub)
open private keepArchive probeLink from FreshSetupPhaseCm
open scoped Classical

set_option maxRecDepth 28000
set_option maxHeartbeats 3200000

abbrev Base := FreshSetupPhaseCm.Tape
abbrev Tape := Base ⊕ FreshAuxPoolCm.Slot

@[expose] def source : Base := .inl (.inl .x)
@[expose] def seed : Base := .inl (.inr (some false))
@[expose] def count : Base := .inl (.inr none)
@[expose] def archive : Base := .inl (.inr (some true))

@[expose] def wrapSeedValue (s : T) : T :=
  .pair .nil
    (.pair s.left
      (.pair s.right.left
        (.pair s.right.right.left
          (.pair s.right.right.right.left
            (.pair s.right.right.right.right (BitYSetup.Field.headValue 0 0))))))

theorem wrapSeedValue_seed (N n : ℕ) (u : T) :
    wrapSeedValue (AddressPoolCm.seed N n u) =
      ScanReader.buffer (SharedSlotTapeCm.header N n 0 0 u) [] := by rfl

private def wrapBody : T :=
  let s := T.arg
  let head := T.literal (BitYSetup.Field.headValue 0 0)
  let body := s.fst.mk (s.snd.fst.mk (s.snd.snd.fst.mk (s.snd.snd.snd.fst.mk (s.snd.snd.snd.snd.mk head))))
  ((T.literal .nil).mk body).mk (.literal (.bit false))

def wrapProgram : T := .pair wrapBody .nil

theorem wrap_call (s : T) :
    Call wrapProgram s (.pair (wrapSeedValue s) (.bit false)) 50 := by
  apply Call.body
  let ρ := TreeIO.frame wrapBody s .nil
  have a : Within .arg ρ s 2 := Within.arg
  have w1 := a.snd.snd.snd.snd.mk (Within.literal (y := BitYSetup.Field.headValue 0 0))
  have w2 := a.snd.snd.snd.fst.mk w1
  have w3 := a.snd.snd.fst.mk w2
  have w4 := a.snd.fst.mk w3
  have w5 := a.fst.mk w4
  have out := ((Within.literal (y := T.nil)).mk w5).mk (Within.literal (y := T.bit false))
  exact out.mono (by omega)

private abbrev WrapFull := Base ⊕ Pair.Port

private def wrapPort : Pair.Port → WrapFull
  | .x => .inl seed
  | p => .inr p

private theorem wrapPort_inj : Function.Injective wrapPort := by
  intro i j h
  cases i <;> cases j <;> cases h <;> rfl

private def wrapLink := injection wrapPort wrapPort_inj

private def wrapArm := Order.Control.one (fun (_ : View WrapFull Cell) i =>
  match i with
  | .inr .second => .push (.bit true)
  | _ => .stay)

private def wrapInner : Block WrapFull :=
  wrapArm.seq (wrapLink.subcall (TreeIO.body wrapProgram))

def wrapSeed : Block Base := BitTape.Mod.Mount.hide wrapInner

def wrapFee (s : T) : ℕ :=
  1 + 1 + TreeIO.bill wrapProgram s (wrapSeedValue s) false 50

theorem wrapSeed_exec (m : Store Base Cell) (s : T) (hs : m seed = TreeIO.tape s) :
    wrapSeed.Exec m (fun i => if i = seed then TreeIO.tape (wrapSeedValue s) else m i) (wrapFee s) := by
  let after : Store Base Cell := fun i => if i = seed then TreeIO.tape (wrapSeedValue s) else m i
  let mid : Store WrapFull Cell := Sum.elim m (fun p => match p with | .second => [.bit true] | _ => [])
  have hArm : wrapArm.Exec (Block.fill Pair.Port m) mid 1 := by
    apply Order.Control.exec
    rintro (i | p)
    · rfl
    · cases p <;> rfl
  have hRun := wrapLink.subrun (TreeIO.one (wrap_call s)) (m := mid) (s := Block.fill Pair.Port after)
    (by intro p; cases p <;> first | rfl | exact hs.symm)
    (by
      intro p
      cases p
      · change TreeIO.tape (wrapSeedValue s) = after seed
        exact (ite_eq_left rfl).symm
      · rfl
      · rfl
      · rfl)
    (by
      rintro (i | p) hOff
      · change m i = after i
        have hNe : i ≠ seed := by
          intro hEq; subst hEq
          have hBad := hOff.symm.trans (wrapLink.forward .x (.inl seed) rfl)
          cases hBad
        exact (ite_eq_right hNe).symm
      · cases p
        · rfl
        · have hBad := hOff.symm.trans (wrapLink.forward .arg (.inr .arg) rfl); cases hBad
        · have hBad := hOff.symm.trans (wrapLink.forward .first (.inr .first) rfl); cases hBad
        · have hBad := hOff.symm.trans (wrapLink.forward .second (.inr .second) rfl); cases hBad)
  exact BitTape.Mod.Mount.hide_exec (P := wrapInner) (hArm.seq hRun)

@[expose] def poolPort : FreshAuxPoolCm.Tape → Tape
  | .inl i => .inr i
  | .inr (.inl false) => .inl source
  | .inr (.inl true) => .inl seed
  | .inr (.inr false) => .inl count
  | .inr (.inr true) => .inl archive

private theorem poolPort_inj : Function.Injective poolPort := by
  rintro (i | (i | i)) (j | (j | j)) h
  · cases h; rfl
  · cases j <;> cases h
  · cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> cases h <;> rfl
  · cases i <;> cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> cases h
  · cases i <;> cases j <;> cases h <;> rfl

def pool := injection poolPort poolPort_inj
@[expose] def base := injection (J := Tape) Sum.inl (fun _ _ => Sum.inl.inj)

@[expose] def start (m : Store Base Cell) : Store Tape Cell :=
  Sum.elim m (fun _ => [])

def drawFields := pool.drawSub FreshAuxPoolCm.block

private def clearSource := Block.clear source
def probe := (((clearSource.seq keepArchive).seq wrapSeed).draw.seq
  (probeLink.drawSub CompactProbeArchiveCm.block))

@[expose] def present (v : View Tape Cell) := (v (.inl archive)).isSome
private def noRows := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw
def block := drawFields.seq (Draw.Block.choose present (base.drawSub probe) noRows)

theorem fields (m : Store Base Cell) {h config : List Cell} {n : ℕ}
    {previous final : List Cell} {w : Stream} {coins : List Bool} {work : ℕ}
    (readyHeader : m source = h) (readySeed : m seed = config)
    (readyCount : m count = Arena.tally n) (readyArchive : m archive = previous)
    (trace : FreshAuxPoolCm.Trace h config n previous final w coins work) :
    let out := overlay pool (start m) (FreshAuxPoolCm.idle h config 0 final)
    drawFields.Exec (start m) out coins (work+1) ∧ Draw.Covers w 0 coins ∧
      out (.inl archive) = final ∧ out (.inl count) = [] := by
  intro out
  obtain ⟨reached, fair⟩ := FreshAuxPoolCm.run trace
  have mounted := drawSub pool poolPort (fun _ => rfl) (m := start m) reached (by
    rintro (_ | (b | b))
    · rfl
    · cases b
      · exact readyHeader.symm
      · exact readySeed.symm
    · cases b
      · exact readyCount.symm
      · exact readyArchive.symm)
  exact ⟨mounted, fair,
    overlay_at pool (start m) _ (i := FreshAuxPoolCm.ledger) rfl,
    overlay_at pool (start m) _ (i := FreshAuxPoolCm.counter) rfl⟩

def fieldState (m : Store Base Cell) (h config final : List Cell) : Store Tape Cell :=
  overlay pool (start m) (FreshAuxPoolCm.idle h config 0 final)

theorem continued (m : Store Base Cell) {h config : List Cell} {n : ℕ}
    {previous final : List Cell} {w : Stream} {fieldCoins probeCoins : List Bool}
    {fieldWork probeWork : ℕ} {after : Store Base Cell}
    (readyHeader : m source = h) (readySeed : m seed = config)
    (readyCount : m count = Arena.tally n) (readyArchive : m archive = previous)
    (trace : FreshAuxPoolCm.Trace h config n previous final w fieldCoins fieldWork)
    (presentRows : final ≠ [])
    (probed : probe.Exec (fun i => fieldState m h config final (.inl i)) after probeCoins probeWork)
    (fresh : Draw.Covers (Fair.drop fieldCoins.length w) 0 probeCoins) :
    let reached := fieldState m h config final
    let settled := overlay base reached after
    block.Exec (start m) settled (fieldCoins ++ probeCoins) (fieldWork+1+1+(probeWork+2)) ∧
      Draw.Covers w 0 (fieldCoins ++ probeCoins) ∧
      ∀ i, settled (.inl i) = after i := by
  intro reached settled
  obtain ⟨built, covered, arch, _⟩ := fields m readyHeader readySeed readyCount readyArchive trace
  have ready : present (peek reached) = true := by
    change (reached (.inl archive)).head?.isSome = true
    have archiveValue : reached (.inl archive) = final := arch
    rw [archiveValue]
    cases final with
    | nil => exact (presentRows rfl).elim
    | cons a rest => rfl
  have step := drawSub base Sum.inl (fun _ => rfl) (m := reached) probed (fun _ => rfl)
  have tail : Draw.Covers w (0+fieldCoins.length) probeCoins := by
    simpa only [Nat.zero_add, Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp fresh)
  exact ⟨built.seq (Draw.Block.choose_yes (D := noRows) (cond := present) ready step),
    Draw.covers_append.mpr ⟨covered, tail⟩, fun i => overlay_at base reached after (i := i) rfl⟩

end FreshAuxProbeMountCm

#print axioms FreshAuxProbeMountCm.wrap_call
#print axioms FreshAuxProbeMountCm.wrapSeed_exec
#print axioms FreshAuxProbeMountCm.fields
#print axioms FreshAuxProbeMountCm.continued
