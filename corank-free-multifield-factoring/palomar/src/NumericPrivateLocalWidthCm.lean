/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateParityRoomCm
public import ScheduledFullPrivateSlotCm
public import PrivatePlanInputCm
import all TenScreenPrivateParityCm
import all PrivatePlanInputCm
import all ScheduledFullPrivateSlotCm

@[expose] public section

/-! Bound the actual chronological row, fixed-counter frame, and
retained parity packet by binary widths of the original inputs. -/
noncomputable section
namespace NumericPrivateLocalWidthCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open MainPrivateScreenReports (State)
open MainPrivateScreenScan (zeroCounts)
open ScheduledPrivateTraceCm (Visit rawTree)
open BitTape.Private.Capture.Slot (model)
open BitYPrivate (rowTree pairCodeTree factorsTree)

set_option maxRecDepth 28000
set_option maxHeartbeats 4600000

private theorem class_pair {N : ℕ} (K : Reduced N) :
    TreeIO.width (pairCodeTree (.ofAccepted K)) ≤ 8*N.size+36 := by
  obtain ⟨a,b⟩ := BitTape.Private.Class.class_width K
  have aw := Genus.width_num K.a
  have bw := BitTape.Private.Class.width_int K.r
  simp only [pairCodeTree,PrivateCanonicalProduct.PairCode.ofAccepted,TreeIO.pair_width,TreeIO.nil_width]
  omega

private theorem residue_width {N : ℕ} (pos : 0 < N) (z : ZMod N) :
    TreeIO.width (residue N z) ≤ 4*N.size+1 := by
  cases N with
  | zero => cases pos
  | succ n =>
    let _ : NeZero (n+1) := ⟨Nat.succ_ne_zero n⟩
    have small := Nat.size_le_size (ZMod.val_lt z).le
    have width := Genus.width_num z.val
    change TreeIO.width (num z.val) ≤ _
    omega

theorem approved_row {N : ℕ} (pos : 0 < N) {I J : Reduced N} {r : PrivateChronological.Row N}
    (seen : BitTape.Private.Endpoint.result I J = .accepted r) :
    TreeIO.width (rowTree r) ≤ 12*N.size+44 := by
  obtain ⟨K,endpoint⟩ := BitTape.Private.Endpoint.endpoint I J pos seen
  have pair := class_pair K
  have scalar := residue_width pos r.scalar
  simp only [rowTree,endpoint,TreeIO.pair_width,TreeIO.nil_width]
  omega

theorem context_width (raw : ℕ) :
    TreeIO.width (PrivatePlanInputCm.context raw) ≤ 4*raw.size+7 := by
  have width := Genus.width_num raw
  simp only [PrivatePlanInputCm.context,TreeIO.pair_width,TreeIO.nil_width]
  omega

theorem frame_tree_width {N : ℕ} (raw : ℕ) (I : Reduced N) :
    TreeIO.width (rawTree I (PrivatePlanInputCm.context raw) PrivatePlanInputCm.caps 0 0 zeroCounts) ≤
      12*N.size+4*raw.size+10000 := by
  have input := Genus.width_num N
  have pair := class_pair I
  have ctx := context_width raw
  have caps : TreeIO.width (BitTape.Private.Capture.config PrivatePlanInputCm.caps) ≤ 4096 := by decide
  have counts : TreeIO.width (BitTape.Private.Capture.counts zeroCounts) ≤ 4096 := by decide
  have one : TreeIO.width (num 1) ≤ 5 := Genus.width_num 1
  have zero : TreeIO.width (num 0) ≤ 1 := Genus.width_num 0
  simp only [rawTree,model,BitTape.Private.Capture.packet,TreeIO.pair_width,Nat.zero_add]
  omega

theorem exponent_widths {a N : ℕ} (s : State a) (fits : a ≤ N) :
    ∀ pe ∈ s.factors, pe.1.size ≤ N.size ∧ pe.2.size ≤ N.size := by
  have prod := (Nat.le_mul_of_pos_right (SmallPart.value s.factors) s.remaining_pos).trans (s.product.le.trans fits)
  exact BitTape.Private.Screens.factor_sizes s.valid prod

private theorem walk_width {fs : SmallPart.Factors} (w : ℕ)
    (fits : ∀ pe ∈ fs, pe.1.size ≤ w ∧ pe.2.size ≤ w) :
    (BitFlagScan.walk BitFlagScan.pair fs).bits ≤ 1+fs.length*(2*w+4) := by
  induction fs with
  | nil => simp [BitFlagScan.walk,BitFlagScan.read]
  | cons pe fs ih =>
    obtain ⟨h,k⟩ := fits pe List.mem_cons_self
    have rest := ih (fun q mem => fits q (List.mem_cons_of_mem _ mem))
    change (pe.1.size+1+(pe.2.size+1)+1)+(BitFlagScan.walk BitFlagScan.pair fs).bits+1 ≤ _
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem parity_room {a N : ℕ} (s : State a) (fit : a ≤ N) (original : T) :
    TenScreenPrivateParityCm.room ⟨original,s.factors⟩ ≤ N.size*(2*N.size+4)+2 := by
  have count := (BitYScreen.limits s).2.1.trans (Nat.size_le_size fit)
  have size := walk_width N.size (exponent_widths s fit)
  have bound := Nat.mul_le_mul_right (2*N.size+4) count
  change (BitFlagScan.walk BitFlagScan.pair s.factors).bits + 1 ≤ _
  omega

theorem factors_width {a N : ℕ} (s : State a) (fit : a ≤ N) :
    TreeIO.width (factorsTree s.factors) ≤ (8*N.size+4)*N.size+1 := by
  have count := (BitYScreen.limits s).2.1.trans (Nat.size_le_size fit)
  exact (BitTape.Private.Screens.factors_width (exponent_widths s fit)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ count) _)

theorem parity_report_width {N : ℕ} {I J : Reduced N} {r : PrivateChronological.Row N}
    (pos : 0 < N) (seen : BitTape.Private.Endpoint.result I J = .accepted r)
    (s : State r.endpoint.a) (fit : r.endpoint.a ≤ N) :
    TreeIO.width (TenScreenPrivateParityCm.result (ScheduledFullPrivateSlotCm.row r s)) ≤
      (12*N.size+44) + ((8*N.size+4)*N.size+1) +
        (1+(N.size+1)*(4*(2*N.size+2)+2)) + 2 := by
  have rWidth := approved_row pos seen
  have factors := factors_width s fit
  have parity := NumericPrivateParityRoomCm.report_width s fit
  change TreeIO.width (.pair (.pair (rowTree r) (factorsTree s.factors))
    (BitYPrivate.listTree num (TenScreenPrivateParityCm.publicRow s.factors))) ≤ _
  simp only [TreeIO.pair_width]
  omega

end NumericPrivateLocalWidthCm

#print axioms NumericPrivateLocalWidthCm.frame_tree_width
#print axioms NumericPrivateLocalWidthCm.parity_room
#print axioms NumericPrivateLocalWidthCm.parity_report_width
