/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MixedExpandedFlagsCm
public import TreeTapePairCm

public section

/-! Produce the mixed probe book, then pair its actual callable bank
with the reached field counts, narrow archive table and ordinals. -/
noncomputable section
namespace MixedExpandedResidentMountCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (state tape width)

set_option maxRecDepth 29000
set_option maxHeartbeats 3400000

inductive Extra where | counts | archive | ordinals | temp
  deriving DecidableEq

abbrev Port := Pair.Port ⊕ Extra

@[expose] def bank (pair : Store Pair.Port Cell) (counts archive ordinals temp : List Cell) : Store Port Cell
  | .inl i => pair i
  | .inr .counts => counts
  | .inr .archive => archive
  | .inr .ordinals => ordinals
  | .inr .temp => temp

@[expose] def residentPort : Port := .inl .x
private def tempPort : Port := .inr .temp

private def pairLink : Link Pair.Port Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def buildLink (reverse : Bool) : Link Once.Port Port where
  toSlot
    | .x => some (if reverse then tempPort else residentPort)
    | .out => some (if reverse then residentPort else tempPort)
  fromSlot
    | .inl .x => some (if reverse then .out else .x)
    | .inr .temp => some (if reverse then .x else .out)
    | _ => none
  forward := by intro i j h; cases reverse <;> cases i <;> cases h <;> rfl
  backward := by
    rintro (p|e) i h
    · cases reverse <;> cases p <;> cases h <;> rfl
    · cases reverse <;> cases e <;> cases h <;> rfl

private def build (reverse : Bool) := (buildLink reverse).subcall TreeTapePairCm.block
private def copy (src : Extra) (neq : src ≠ .temp) := Block.copy (.inr src : Port) tempPort (by
  intro h; cases h; exact neq rfl)
private def move := Block.move tempPort residentPort (by nofun)
@[expose] def choose : T := .pair (.mk T.arg.fst.fst (.literal (.bit false))) .nil
private def project := pairLink.subcall (TreeIO.body choose)
private def combine := pairLink.subcall MixedProbeBooksCm.block

def block :=
  let a := combine.seq project
  let b := a.seq (copy .counts (by decide))
  let c := b.seq (build false)
  let d := c.seq move
  let e := d.seq (copy .archive (by decide))
  let f := e.seq (build true)
  let g := f.seq (copy .ordinals (by decide))
  g.seq (build true)

private theorem copy_exec (q : Store Pair.Port Cell) (cnt arc ord : List Cell)
    (src : Extra) (neq : src ≠ .temp) (xs : List Cell) (stored : bank q cnt arc ord [] (.inr src)=xs) :
    (copy src neq).Exec (bank q cnt arc ord []) (bank q cnt arc ord xs) (3*xs.length+4) :=
  Block.copy_exec (.inr src : Port) tempPort (by intro h; cases h; exact neq rfl)
    stored rfl rfl (by rintro (_|e) h; rfl; cases e <;> first | rfl | exact (h rfl).elim)

theorem mounted (c : MixedExpandedFlagsCm.Resident) (main wide narrow : T)
    (book : c.mixed.book = (MixedProbeBooksCm.merged main wide narrow).left.left) :
    let packet := MixedProbeBooksCm.merged main wide narrow
    let orders := T.pair (num c.base) (num c.wideBase)
    let archive := PairedArchiveParityOrdinalCm.table 0 c.archive
    let counts := c.mixed.counts
    block.Exec (bank (state (MixedProbeBooksCm.input main wide narrow) true) (tape counts) (tape archive) (tape orders) [])
      (bank (state c.tree false) (tape counts) (tape archive) (tape orders) [])
      ((((((((TreeIO.bill MixedProbeBooksCm.program (MixedProbeBooksCm.input main wide narrow) packet true 64 + 1 +
         TreeIO.bill choose packet c.mixed.book false 6) + 1 + (3*width counts+4)) + 1 +
          TreeTapePairCm.fee c.mixed.book)+1+(4*width c.mixed.tree+7))+1+(3*width archive+4))+1+
          TreeTapePairCm.fee archive)+1+(3*width orders+4))+1+TreeTapePairCm.fee orders) := by
  intro packet orders archive counts
  let data (q : Store Pair.Port Cell) (s : List Cell) := bank q (tape counts) (tape archive) (tape orders) s
  let b := c.mixed.book
  let f := c.mixed.tree
  let h := T.pair archive f
  let raw := state (MixedProbeBooksCm.input main wide narrow) true
  have a := pairLink.subrun (MixedProbeBooksCm.produce main wide narrow)
    (m:=data raw []) (s:=data (state packet true) [])
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|p) h; cases h; cases p <;> rfl)
  have picked : Call choose packet (.pair b (.bit false)) 6 := by
    apply Call.body
    have x : Within .arg (TreeIO.frame choose.left packet .nil) packet 2 := .arg
    have bookData : Within T.arg.fst.fst (TreeIO.frame choose.left packet .nil) b 4 := by
      change Within T.arg.fst.fst (TreeIO.frame choose.left packet .nil) c.mixed.book 4
      rw [book]
      exact x.left.left
    exact bookData.mk Within.literal
  have p := pairLink.subrun (TreeIO.one picked) (m:=data (state packet true) [])
    (s:=data (state b false) []) (fun _=>rfl) (fun _=>rfl) (by rintro (_|p) h; cases h; cases p <;> rfl)
  have cp := copy_exec (state b false) (tape counts) (tape archive) (tape orders) .counts (by decide) (tape counts) rfl
  have joined := (buildLink false).subrun (TreeTapePairCm.exec b counts)
    (m:=data (state b false) (tape counts)) (s:=data (Pair.setup [] [] [] []) (tape f))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (p|e) h
      · cases p <;> first | rfl | cases h
      · cases e <;> first | rfl | cases h)
  have moved := Block.move_exec tempPort residentPort (by nofun)
    (m:=data (Pair.setup [] [] [] []) (tape f)) (s:=data (state f false) []) (a:=tape f)
    rfl rfl rfl rfl (by
      rintro (p|e) ns nd
      · cases p <;> first | rfl | exact (nd rfl).elim
      · cases e <;> first | rfl | exact (ns rfl).elim)
  have cpA := copy_exec (state f false) (tape counts) (tape archive) (tape orders) .archive (by decide) (tape archive) rfl
  have joinA := (buildLink true).subrun (TreeTapePairCm.exec archive f)
    (m:=data (state f false) (tape archive)) (s:=data (state h false) [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (p|e) h
      · cases p <;> first | rfl | cases h
      · cases e <;> first | rfl | cases h)
  have cpO := copy_exec (state h false) (tape counts) (tape archive) (tape orders) .ordinals (by decide) (tape orders) rfl
  have joinO := (buildLink true).subrun (TreeTapePairCm.exec orders h)
    (m:=data (state h false) (tape orders)) (s:=data (state c.tree false) [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (p|e) h
      · cases p <;> first | rfl | cases h
      · cases e <;> first | rfl | cases h)
  simpa only [block,combine,project,build,move,b,f,TreeIO.tape_len] using
    ((((((((a.seq p).seq cp).seq joined).seq moved).seq cpA).seq joinA).seq cpO).seq joinO)

end MixedExpandedResidentMountCm

#print axioms MixedExpandedResidentMountCm.mounted
