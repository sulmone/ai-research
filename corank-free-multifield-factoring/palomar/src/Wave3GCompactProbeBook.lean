/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GProbeResident
public import BitTapeProbeCacheWrite
import all BitTapeProbeCacheWrite

@[expose] public section

noncomputable section

namespace Wave3GCompactProbeBook

open BitTape BitXCode BitYCost
open BitTape.Probe.Cache
open NativeMixedLedger (FieldSlot)
open BitYFamily (slot Lookups)
open BitYFlag (PricedProbe)
open NativeInitializedField (Proposal)
open NativeProbeIdealField (count)
open BitYProbeCount (access)
open TreeIO (width)
open scoped Classical

set_option maxRecDepth 36000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 20000

variable {N m : ℕ} {n : FieldSlot m → ℕ}
  (P : ∀ i, Proposal N (n i)) (x : LateUniformProbeFamily.Tuple P)

def packed := bank (fun i => vec (fun j => item (x i j)))

def readerPrice (N m L : ℕ) := access m+L+fee (N.size^8) (access (N.size^8)+21)+60
def collectorPrice (N m L : ℕ) := readerPrice N m L+fee m (readerPrice N m L+8)+40

/-- Only the returned prime and root are copied. The probe evaluation
environments are not part of the serialized archive. -/
theorem collect_one {raw metaFn : T} {L : ℕ}
    (metadata : ∀ i, ∃ y, Call metaFn (slot i) y L ∧
      y.right.right.right.right.left = num (count (P i)))
    (rawCalls : Lookups (PricedProbe P) (access m+15) x raw)
    (small : ∀ i, count (P i)≤N.size^8) (i : FieldSlot m) :
    Call (.pair field (.pair raw metaFn)) (slot i)
      (vec (fun j => item (x i j))) (readerPrice N m L) := by
  obtain ⟨v,f,calls⟩ := rawCalls i
  obtain ⟨y,counts,eq⟩ := metadata i
  let h := T.pair raw metaFn
  have o : Within .outer (.pair (slot i) (.pair field h)) h 3 := Within.outer
  have c := (counts.run o.right Within.arg).snd.snd.snd.snd.fst
  rw [eq] at c
  have vv := Within.mk (Within.literal (y:=BitTape.Probe.Cache.read)) (f.run o.left Within.arg)
  have bound := fee_mono (small i) (Nat.add_le_add_right (access_mono (small i)) 21)
  apply Call.body
  apply Within.mono (build vv c (fun j => item (x i j)) (b:=access (count (P i))+21) ?_)
  · unfold readerPrice
    omega
  · intro j
    obtain ⟨_,g,y⟩ := calls j
    exact sanitized y g

/-- Run Brown's existing compact collector on any finite slot count. -/
theorem collect_all {raw metaFn : T} {L : ℕ}
    (metadata : ∀ i, ∃ y, Call metaFn (slot i) y L ∧
      y.right.right.right.right.left = num (count (P i)))
    (rawCalls : Lookups (PricedProbe P) (access m+15) x raw)
    (small : ∀ i, count (P i)≤N.size^8) (ρ : T) :
    Within collect (.pair (.pair (.pair field (.pair raw metaFn)) (num m))
      (.pair collect ρ)) (packed P x) (collectorPrice N m L) := by
  let u := T.pair field (.pair raw metaFn)
  let g := fun i : FieldSlot m => vec (fun j => item (x i j))
  have arg : Within .arg (.pair (.pair u (num m)) (.pair collect ρ)) (.pair u (num m)) 2 := Within.arg
  have c (i : Fin m) : Call (.pair aux u) (num i.val) (g (some i)) (readerPrice N m L+8) :=
    Call.body (((collect_one P x metadata rawCalls small (some i)).run Within.outer (Within.arg.mk Within.literal)).mono
      (by omega))
  have first := (collect_one P x metadata rawCalls small none).run arg.left (Within.literal (y:=.nil))
  have rest := build (Within.mk (Within.literal (y:=aux)) arg.left) arg.right (fun i => g (some i)) c
  exact (Within.mk Within.literal (first.mk rest)).mono (by unfold collectorPrice;omega)

theorem packed_lookup : Lookups (PricedProbe P) (access m+15) x (packed P x) := by
  intro i
  refine ⟨_,read_bank (fun i => vec (fun j => item (x i j))) i,?_⟩
  intro j
  exact ⟨_,read_vec (fun j => item (x i j)) j,correct_item _⟩

/-- A bound for the actual serialized book after sanitizing its lookup
closures. This grows linearly in the number of fields. -/
theorem packed_width (large : 64≤N.size) (degrees : ∀i,2*(n i+2)≤N.size)
    (coeff : ∀i t,((P i).form t).natAbs≤N) :
    width (packed P x)≤ space m (span (N.size^8) (8*BitTape.Probe.primeBits N+7)) := by
  apply bank_width
  intro i
  have count := PhysicalProbeSourceLaw.singleCap (P i) large (degrees i) (coeff i)
  apply le_trans (vec_width _ (b:=8*BitTape.Probe.primeBits N+7) ?_)
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _
  intro j
  have prec := PhysicalProbePrecisionBound.precisionBound (P i) (LateUniformProbeFamily.width N)
    large (degrees i) (coeff i) le_rfl
  have upper := (Finset.mem_Ioc.mp (NativePhysicalPrepared.probe_band (P i)
    (LateUniformProbeFamily.drawn P x i j))).2
  have h := Nat.size_le_size upper
  rw [ProbePrintedWindow.xNat,Nat.size_pow] at h
  have g : (x i j).val.p.size ≤ BitTape.Probe.primeBits N :=
    h.trans (Nat.add_le_add_right (Nat.pow_le_pow_left prec 8) 1)
  have a := Genus.width_num (x i j).val.p
  have b := BitTape.Probe.width_residue (x i j).val.r (x i j).val.prime
  simp only [item,TreeIO.pair_width,TreeIO.nil_width]
  omega

end Wave3GCompactProbeBook

#print axioms Wave3GCompactProbeBook.collect_all
#print axioms Wave3GCompactProbeBook.packed_lookup
#print axioms Wave3GCompactProbeBook.packed_width
