/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivatePaidTraceCm
public import Batteries.Tactic.OpenPrivate
public import PrivateAcquisitionCm
import all PrivateAcquisitionCm
public import NumericFullPrivateAcquisitionCm
import all NumericFullPrivateAcquisitionCm
public import PrivateSharedBootCm
import all PrivateSharedBootCm
public import PrivateBootPreparationCm
import all PrivateBootPreparationCm

public section

/-! State the exact outer acquisition bill above a reached paid collector.
The numerical shared draw and frame allocator run on the original tapes. -/
noncomputable section
namespace NumericPrivatePaidAcquisitionCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps)
open PrivateArrayQuotaMountCm (Query raw)
open PrivateAcquisitionCm (Prep Collector bank startTrace dropQueue)
open NumericFullPrivateAcquisitionCm (start)
open private shared prepared collector admitted stay from PrivateAcquisitionCm
open private arrayPhase from NumericFullPrivateAcquisitionCm
open private prepare commit prepare_call commit_call from PrivateSharedBootCm

set_option maxRecDepth 33000
set_option maxHeartbeats 5800000

def sharedPrice (N raw : ℕ) (ctx : T) (caps : Caps) (I : Reduced N) : ℕ :=
  Suspend.roundFee prepare commit (PrivateSharedBootCm.input N raw ctx caps) (.pair (num raw) (num N))
    (BitTape.Private.Class.returned (some I)) (PrivateSharedBootCm.model ctx caps I)
    true true 10 80 (NumericPrivateClassCallCm.price raw N)

theorem shared_draw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N raw : ℕ} (odd : Odd N) (ctx : T) (caps : Caps) {coins tail : List Bool} {I : Reduced N}
    (margin : BitXUncut.margin N ≤ tail.length)
    (sample : NumericPrivateDrawCm.cursor rh grh raw N coins = (some I,tail)) :
    ∃ used, coins = used ++ tail ∧ NumericPrivateSharedBootCm.block.Exec
      (TreeIO.state (PrivateSharedBootCm.input N raw ctx caps) true)
      (TreeIO.state (PrivateSharedBootCm.model ctx caps I) true) used (sharedPrice N raw ctx caps I) := by
  obtain ⟨used,split,draw⟩ := NumericPrivateClassCallCm.run rh grh odd margin sample
  exact ⟨used,split,by simpa only [NumericPrivateSharedBootCm.block,sharedPrice,PrivateSharedBootCm.output,
    Option.isSome_some] using Suspend.go (prepare_call N raw ctx caps) draw (commit_call N raw ctx caps (some I))⟩

theorem queue_length (boot : T) (rows : ℕ) :
    (PrivateBootArrayCm.framesFor boot rows).length = rows*(TreeIO.width boot+1) := by
  have width : (PrivateBootArrayCm.frame boot).length = TreeIO.width boot+1 := by
    simp only [PrivateBootArrayCm.frame,List.length_append,List.length_reverse,TreeIO.tape_len,
      List.length_cons,List.length_nil,Nat.zero_add]
  induction rows with
  | zero => simp [PrivateBootArrayCm.framesFor]
  | succ rows ih =>
    change (PrivateBootArrayCm.frame boot ++ PrivateBootArrayCm.framesFor boot rows).length =
      (rows+1)*(TreeIO.width boot+1)
    rw [List.length_append,width,ih,Nat.succ_mul]
    omega

theorem array_price (boot : T) (rows : ℕ) :
    PrivateBootArrayCm.price boot rows = rows*(4*TreeIO.width boot+17)+5*rows.size+7 := by
  unfold PrivateBootArrayCm.price PrivateBootArrayCm.lapPrice Expand.price
  ring

section Frames
open private quota decode arrayLink from PrivateBootPreparationCm

@[expose] def decodePrice (q : Query) : ℕ :=
  let data := PrivateArrayQuotaMountCm.output q
  Pair.cost (TreeIO.token data) 0
    (BitZGate.fuel (TreeNumericPortCm.code true) (TreeIO.token data) 0 (TreeNumericPortCm.visits data))
    (raw q) 0

@[expose] def framePrice (boot : T) (q : Query) : ℕ :=
  ((PrivateArrayQuotaMountCm.price q + 1 + 3) + 1 + decodePrice q) + 1 + PrivateBootArrayCm.price boot (raw q)

theorem frames (boot : T) (q : Query) :
    PrivateBootPreparationCm.block.Exec (PrivateBootPreparationCm.start boot q)
      (PrivateBootPreparationCm.finish boot q) (framePrice boot q) := by
  let raw := PrivateArrayQuotaMountCm.raw q
  let data := PrivateArrayQuotaMountCm.output q
  let zero := PrivateBootArrayCm.bank (TreeIO.tape boot) [] [] [] []
  let withCount := PrivateBootArrayCm.bank (TreeIO.tape boot) (Compact.bin raw) [] [] []
  let staged := PrivateBootPreparationCm.bank zero (TreeIO.state data true)
  let cleared := PrivateBootPreparationCm.bank zero (TreeIO.state data false)
  let ready := PrivateBootPreparationCm.bank withCount (TreeIO.state data false)
  have a := quota.subrun (PrivateArrayQuotaMountCm.exec q)
    (m := PrivateBootPreparationCm.start boot q) (s := staged)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have b : (Block.clear (.inr .second)).Exec staged cleared 3 := by
    exact Block.clear_exec (a := [.bit true]) _ rfl rfl (by
      rintro (_ | i) h
      · rfl
      · cases i <;> first | rfl | exact (h rfl).elim)
  have c := decode.subrun (TreeNumericPortCm.exec true data raw ⟨_, rfl⟩)
    (m := cleared) (s := ready)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (i | j) h
      · cases i <;> first | rfl | cases h
      · rfl)
  have d := arrayLink.subrun (PrivateBootArrayCm.exec boot raw [])
    (m := ready) (s := PrivateBootPreparationCm.finish boot q)
    (by intro i; rfl) (by intro i; simp only [List.append_nil]; rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  simpa only [PrivateBootPreparationCm.block,framePrice,decodePrice,raw,data] using ((a.seq b).seq c).seq d

end Frames

theorem resumed (q : Query) (k : ℕ) (ctx : T) (caps : Caps)
    (I : Reduced q.N) {first used : List Bool} {drawWork arrayWork : ℕ}
    (arrived : NumericPrivateSharedBootCm.block.Exec
      (TreeIO.state (PrivateSharedBootCm.input q.N k ctx caps) true)
      (TreeIO.state (PrivateSharedBootCm.model ctx caps I) true) first drawWork)
    (out : Store Collector Cell) (empty : out (.inr false) = [])
    (recorded : NumericFullPrivateTraceCm.block.Exec
      (startTrace q.N (PrivateBootArrayCm.framesFor (PrivateSharedBootCm.model ctx caps I)
        (PrivateArrayQuotaMountCm.raw q))) out used arrayWork) :
    NumericFullPrivateAcquisitionCm.block.Exec (start q k ctx caps)
      (bank (dropQueue (PrivateBootPreparationCm.finish (PrivateSharedBootCm.model ctx caps I) q))
        (TreeIO.state (PrivateSharedBootCm.model ctx caps I) true) out) (first ++ used)
        (drawWork + 1 + (framePrice (PrivateSharedBootCm.model ctx caps I) q + 1 + arrayWork + 2)) := by
  let model := PrivateSharedBootCm.model ctx caps I
  let init := PrivateBootPreparationCm.start model q
  let ready := PrivateBootPreparationCm.finish model q
  let sharedState := TreeIO.state model true
  let mid := bank init sharedState (startTrace q.N [])
  let loaded := bank ready sharedState (startTrace q.N [])
  have initial := shared.drawRun arrived (m := start q k ctx caps) (s := mid)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((i | j) | (k | d)) h
      · cases i <;> first | rfl | cases h
      · rfl
      · cases k <;> rfl
      · rcases d with (_ | b)
        · rfl
        · cases b <;> rfl)
  have generated := frames model q
  have assembled := prepared.subrun generated (m := mid) (s := loaded)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (i | (_ | b))) h
      · cases h
      · cases i <;> rfl
      · rfl
      · cases b <;> rfl)
  have actual := collector.drawRun recorded
    (m := loaded) (s := bank (dropQueue ready) sharedState out)
    (by rintro (_ | b); rfl; cases b <;> rfl)
    (by rintro (_ | b); rfl; cases b <;> first | rfl | exact empty)
    (by
      rintro ((i | j) | (k | d)) h
      · cases i <;> first | rfl | cases h
      · rfl
      · cases k <;> rfl
      · rcases d with (_ | b)
        · cases h
        · cases b <;> first | rfl | cases h)
  have entered := Draw.Block.choose_yes (D := stay) (cond := admitted) rfl (assembled.draw.seq actual)
  simpa only [NumericFullPrivateAcquisitionCm.block,arrayPhase,List.nil_append,model] using initial.seq entered

end NumericPrivatePaidAcquisitionCm

#print axioms NumericPrivatePaidAcquisitionCm.shared_draw
#print axioms NumericPrivatePaidAcquisitionCm.frames
#print axioms NumericPrivatePaidAcquisitionCm.resumed
