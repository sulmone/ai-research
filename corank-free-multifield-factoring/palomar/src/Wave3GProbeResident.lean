/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GProbeTableRate
public import BitYCertifiedFamily
import all BitYCertifiedFamily

@[expose] public section

noncomputable section

namespace Wave3GProbeResident

open BitTape BitXCode BitYCost BitYFamily BitYSetup
open BitYProbeCount (Correct reportFee rawFee)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughInitializedSetupPacket (Accepted)
open RoughReachedSetupData (numbers)
open SharedProbeTablesCm (forms)

set_option maxRecDepth 26000
set_option maxHeartbeats 9500000
set_option synthInstance.maxSize 6500
open scoped Classical

/-- The serialized common-degree field bank supplies the actual resident
metadata and field closures. The report budget is the remaining call
limit; no independent probe metadata is assumed. -/
theorem resident_from_archive {N n m A K B V : ℕ}
    {rows : Accepted n × List (Accepted n)} {raw : T}
    (len : rows.2.length=m) (data : PricedRows n n K rows raw)
    (P : FieldSlot m→Proposal N n) (same : ∀ i,forms rows len i=(P i).form)
    (ok : Correct) (bound : ∀ i j,((P i).form j).natAbs≤N)
    (coeffSize : ∀ i j,(forms rows len i j).natAbs.size≤B)
    (fees : ∀ i, reportFee N n (numbers (P i) (LateUniformProbeFamily.width N)).precision A K N.size
      (rawFee N n (numbers (P i) (LateUniformProbeFamily.width N)).precision)≤V) :
    let a := fun i => numbers (P i) (LateUniformProbeFamily.width N)
    Resident P (forms rows len) same a (fun _=>rfl) ok A
      (SharedProbeTablesCm.degrees N n raw) (SharedProbeTablesCm.proposals N n raw)
      (SharedProbeTablesCm.coeffs N n raw) (SharedProbeTablesCm.sizes N n raw)
      (SharedProbeTablesCm.visit N n m B K) V := by
  intro a
  have metaEq : (fun i => BitIntegerProbeCursor.numbers N n (forms rows len i)
      (LateUniformProbeFamily.width N))=a := by
    funext i
    rw [same i, BitIntegerProbeCursor.numbers_value]
  have tables := SharedProbeTablesCm.install_tables (N:=N) len data coeffSize
  rw [metaEq] at tables
  exact BitYProbeCount.resident P (forms rows len) same a (fun _=>rfl) ok A
    (by rfl) tables bound fees

/-- The installed header copies the archive four times and adds fixed
closures, numeric degree and field-count words. -/
theorem header_width (N n m A : ℕ) (raw : T) :
    TreeIO.width (FreshProbeTapeCm.header N m A (SharedProbeTablesCm.degrees N n raw)
      (SharedProbeTablesCm.proposals N n raw) (SharedProbeTablesCm.coeffs N n raw)
      (SharedProbeTablesCm.sizes N n raw)) ≤
    4*TreeIO.width raw+20*N.size+32*n.size+4*m.size+4*A.size+
    (TreeIO.width BitYSetup.degree+TreeIO.width absent+TreeIO.width form+TreeIO.width metadata+37) := by
  simp only [FreshProbeTapeCm.header,SharedProbeTablesCm.degrees,SharedProbeTablesCm.proposals,
    SharedProbeTablesCm.coeffs,SharedProbeTablesCm.sizes,σ,TreeIO.pair_width]
  have hN := Genus.width_num N
  have hn := Genus.width_num n
  have hm := Genus.width_num m
  have hA := Genus.width_num A
  omega

end Wave3GProbeResident

#print axioms Wave3GProbeResident.resident_from_archive

#print axioms Wave3GProbeResident.header_width
