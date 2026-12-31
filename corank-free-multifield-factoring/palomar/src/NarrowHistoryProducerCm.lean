/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowHistoryWidthMountCm
public import NarrowHistoryBandWireMountCm
public import NarrowHistoryRollCm
import all NarrowHistoryBandWireMountCm

@[expose] public section

/-! Install the reached band numerals, emit the two shell tapes,
and prepare the one native join for this history band. -/
noncomputable section
namespace NarrowHistoryProducerCm

open BitTape BitXCode BitTape.Packing
open NarrowHistoryDenseSearchCm (armed)
open NarrowHistoryShellMountCm (Core Band Tape copyWindows planned)
open NarrowHistoryDensePortsCm (History)
open CompactSourceTemplateCm (Window)

set_option maxRecDepth 38000
set_option maxHeartbeats 7600000
set_option synthInstance.maxSize 155000

def load (width : Block Tape) := (NarrowHistoryCapsMountCm.block.seq NarrowHistoryBandWireMountCm.block).seq width

def block (width : Block Tape) := NarrowHistoryShellMountCm.block (load width)

def fixedBlock := block NarrowHistoryWidthMountCm.block
def callback := NarrowHistoryDenseSearchCm.callback fixedBlock
def roll := NarrowHistoryRollCm.block callback

theorem loaded (width : Block Tape) {m : Store Tape Cell} (N n Q r : ℕ) (seed : T) (w : Window)
    (pos : 0<N)
    (source : m NarrowHistoryCapsMountCm.headerAt=TreeIO.tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (sourceFree : m NarrowHistoryCapsMountCm.sourceAt=[]) (bulkFree : m NarrowHistoryCapsMountCm.bulkAt=[])
    (resident : let cap := NarrowHistoryCapsMountCm.placed m N true true
      cap NarrowHistoryBandWireMountCm.bandAt=BandTargetWindowFramesCm.suffix w ∧
      cap NarrowHistoryBandWireMountCm.limitsAt=[] ∧ cap NarrowHistoryBandWireMountCm.bulkAt=[])
    {ready : Store Tape Cell} {work : ℕ}
    (widthReady : width.Exec (NarrowHistoryBandWireMountCm.placed (NarrowHistoryCapsMountCm.placed m N true true) w true)
      ready work) :
    ∃ paid, (load width).Exec m ready paid := by
  obtain ⟨_,caps⟩ := NarrowHistoryCapsMountCm.reached m N n Q r seed pos source sourceFree bulkFree
  obtain ⟨_,geometry⟩ := NarrowHistoryBandWireMountCm.reached _ w resident.1 resident.2.1 resident.2.2
  exact ⟨_,(caps.seq geometry).seq widthReady⟩

theorem literal_ready (m : Store Tape Cell) (N n Q r : ℕ) (seed : T) (w : Window)
    (pos : 0<N)
    (source : m NarrowHistoryCapsMountCm.headerAt=TreeIO.tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (sourceFree : m NarrowHistoryCapsMountCm.sourceAt=[]) (bulkFree : m NarrowHistoryCapsMountCm.bulkAt=[])
    (resident : let cap := NarrowHistoryCapsMountCm.placed m N true true
      cap NarrowHistoryBandWireMountCm.bandAt=BandTargetWindowFramesCm.suffix w ∧
      cap NarrowHistoryBandWireMountCm.limitsAt=[] ∧ cap NarrowHistoryBandWireMountCm.bulkAt=[])
    (widthFree : m NarrowHistoryWidthMountCm.numericAt=[]) :
    let ready := NarrowHistoryBandWireMountCm.placed (NarrowHistoryCapsMountCm.placed m N true true) w true
    ∃ paid, (load NarrowHistoryWidthMountCm.block).Exec m (NarrowHistoryWidthMountCm.placed ready N) paid := by
  intro ready
  have original : ready NarrowHistoryCapsMountCm.headerAt=TreeIO.tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed) := by
    simpa [ready,NarrowHistoryBandWireMountCm.placed,NarrowHistoryCapsMountCm.placed,
      show NarrowHistoryCapsMountCm.headerAt≠NarrowHistoryBandWireMountCm.limitsAt by nofun,
      show NarrowHistoryCapsMountCm.headerAt≠NarrowHistoryBandWireMountCm.bulkAt by nofun,
      show NarrowHistoryCapsMountCm.headerAt≠NarrowHistoryCapsMountCm.sourceAt by nofun,
      show NarrowHistoryCapsMountCm.headerAt≠NarrowHistoryCapsMountCm.bulkAt by nofun] using source
  have blank : ready NarrowHistoryWidthMountCm.numericAt=[] := by
    simpa [ready,NarrowHistoryBandWireMountCm.placed,NarrowHistoryCapsMountCm.placed,
      show NarrowHistoryWidthMountCm.numericAt≠NarrowHistoryBandWireMountCm.limitsAt by nofun,
      show NarrowHistoryWidthMountCm.numericAt≠NarrowHistoryBandWireMountCm.bulkAt by nofun,
      show NarrowHistoryWidthMountCm.numericAt≠NarrowHistoryCapsMountCm.sourceAt by nofun,
      show NarrowHistoryWidthMountCm.numericAt≠NarrowHistoryCapsMountCm.bulkAt by nofun] using widthFree
  obtain ⟨_,widthRun⟩ := NarrowHistoryWidthMountCm.reached ready N n Q r seed original blank
  exact loaded NarrowHistoryWidthMountCm.block (m:=m) N n Q r seed w pos source sourceFree bulkFree resident widthRun

theorem produced (width : Block Tape) {m base next : Store Core Cell} {opened ready filled : Store Tape Cell}
    {copyWork loadWork shellWork prepWork room : ℕ} {coins : List Bool}
    (windows : copyWindows.Exec (Block.fill Band m) opened copyWork)
    (installed : (load width).Exec opened ready loadWork)
    (shells : planned.Exec ready filled coins shellWork)
    (prepared : NarrowHistoryBulkInputCm.block.Exec base next prepWork)
    (stored : ∀ i,filled (.inl i)=base i)
    (space : ∀ i : Band,(filled (.inr i)).length≤room) :
    ∃ paid, (block width).Exec m next coins paid :=
  NarrowHistoryShellMountCm.continued (load width) (windows.seq installed) shells prepared stored space

end NarrowHistoryProducerCm

#print axioms NarrowHistoryProducerCm.loaded
#print axioms NarrowHistoryProducerCm.literal_ready
#print axioms NarrowHistoryProducerCm.produced
