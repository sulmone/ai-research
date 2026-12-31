/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCompactProbeBook
public import Wave3GProbeVisitRate

@[expose] public section

namespace Wave3GCompactProbeRate

open BitYBackend (Rate Cost)
open BitTape.Probe.Cache
open Wave3GCompactProbeBook

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem access_rate {X : ℕ → Type} {η : ℝ} {m : Cost X} (hm : Rate η m) :
    Rate η (fun N x=>BitYProbeCount.access (m N x)) :=
  hm.right (((Rate.c 15).left hm.size).add (Rate.c 30))

theorem collector_rate {X : ℕ → Type} {η : ℝ} {m L : Cost X}
    (slots : Rate η m) (lookup : Rate η L) :
    Rate (η+η) (fun N x=>collectorPrice N (m N x) (L N x)) := by
  have cn (n : ℕ) := Rate.c (X:=X) n
  have cη (n : ℕ) := (cn n).widen slots.sign
  have pos : η≤η+η := le_add_of_nonneg_right slots.sign
  have c2 (n : ℕ) := (cη n).widen pos
  have count := (Rate.bits (X:=X)).pow 8
  have access := access_rate count
  have vec : Rate 0 (fun N (_ : X N) => fee (N.size^8) (BitYProbeCount.access (N.size^8)+21)) :=
    (count.left (((access.add (cn 21)).add ((cn 30).left count)).add (cn 40))).add (cn 7)
  have localRate := (((access_rate slots).add lookup).add (vec.widen slots.sign)).add (cη 60)
  have final := (slots.mul (((localRate.add (cη 8)).add ((cn 30).left slots)).add (cη 40))).add (c2 7)
  exact ((localRate.widen pos).add final).add (c2 40)

theorem packed_width_rate {X : ℕ → Type} {η : ℝ} {m : Cost X} (slots : Rate η m) :
    Rate η (fun N x=>space (m N x) (span (N.size^8) (8*BitTape.Probe.primeBits N+7))+4) := by
  have cn (n : ℕ) := Rate.c (X:=X) n
  have cη (n : ℕ) := (cn n).widen slots.sign
  have bits := Rate.bits (X:=X)
  have prime : Rate (X:=X) 0 (fun N _=>BitTape.Probe.primeBits N) := ((bits.pow 7).pow 8).add (cn 1)
  have atom := ((cn 8).left prime).add (cn 7)
  have field := ((bits.pow 8).left (((cn (BitTape.TreeIO.width dispatch)).add atom).add (cn 2))).add (cn 1)
  have bank := (slots.right (((cn (BitTape.TreeIO.width dispatch)).add field).add (cn 2))).add (cη 1)
  exact ((((cη (BitTape.TreeIO.width choose)).add (field.widen slots.sign)).add bank).add (cη 2)).add (cη 4)

end Wave3GCompactProbeRate

#print axioms Wave3GCompactProbeRate.collector_rate
#print axioms Wave3GCompactProbeRate.packed_width_rate
