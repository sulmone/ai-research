/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddSourceQueueCm
public import NarrowOddCertificateCommitCm
public import BitTapePackFast
import all BitTapePackFast

public section

/-! Emit one target-keyed row per complete certificate from the actual
chronological source scan. Preserve singleton source-only certificates. -/
noncomputable section
namespace NarrowOddTargetRowsCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open BitTape.Packing.Walk (cells)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (record)

set_option maxRecDepth 35000
set_option maxHeartbeats 5200000

@[expose] def raw (c : Option Certificate) : T := (c.map record).getD .nil

@[expose] def numbered (c : Option Certificate) : Option Row := c.map (fun cert=>(cert.1,TreeIO.word (record cert)))

@[expose] def rows (cs : List (Option Certificate)) : List Row := cs.filterMap numbered

@[expose] def key (c : Option Certificate) := (c.map Prod.fst).getD 0

structure Job where
  certificate : Option Certificate
  width : ℕ
  fits : key certificate < 2^width

@[expose] def input (j : Job) : T := raw j.certificate
@[expose] def context (j : Job) : T := num j.width
@[expose] def env (j : Job) : T := .pair (input j) (context j)
@[expose] def room (j : Job) : ℕ := j.width + TreeIO.width (input j) + 32
@[expose] def output (j : Job) : L := BitTape.input j.width (numbered j.certificate).toList

private theorem presence : Fast env room (fun j=>.bit j.certificate.isSome) := by
  refine ⟨T.branch T.arg.fst (.literal (.bit false)) (.literal (.bit true)),fun _=>12,.const 12,?_⟩
  intro j outer
  have a : Within .arg (T.pair (env j) outer) (env j) 2 := Within.arg
  cases h : j.certificate with
  | none =>
    have test := a.left
    rw [show input j=.nil by simp [input,raw,h]] at test
    simp only [h, Option.isSome_none]
    exact (test.no Within.literal).mono (by decide)
  | some c =>
    have test := a.left
    rw [show input j=.pair (num c.1) c.2 by simp [input,raw,h,record]] at test
    simp only [h, Option.isSome_some]
    exact (test.yes Within.literal).mono (by decide)

private theorem parent : Num env room (fun j=>key j.certificate) := by
  refine ⟨Small.scale.mono (fun j=>(Nat.size_le.mpr j.fits).trans (by unfold room; omega)),
    ⟨T.branch T.arg.fst (.literal (num 0)) T.arg.fst.fst,fun _=>12,.const 12,?_⟩⟩
  intro j outer
  have a : Within .arg (T.pair (env j) outer) (env j) 2 := Within.arg
  cases h : j.certificate with
  | none =>
    have test := a.left
    rw [show input j=.nil by simp [input,raw,h]] at test
    simp only [h, key, Option.map_none, Option.getD_none]
    exact (test.no Within.literal).mono (by decide)
  | some c =>
    have test := a.left
    rw [show input j=.pair (num c.1) c.2 by simp [input,raw,h,record]] at test
    simp only [h, key, Option.map_some, Option.getD_some]
    exact (test.yes test.left).mono (by decide)

private theorem data : Fast env room (fun j=>cells (bits (TreeIO.word (input j)))) := by
  refine ⟨T.app (.literal (.pair TreeIO.write .nil)) (T.arg.fst.mk (.literal .nil)),
    (fun j=>40*TreeIO.width (input j)+16),
    ((Small.const 40).mul (Small.scale.mono (fun j=>by unfold room; omega))).add (.const 16),?_⟩
  intro j outer
  have a : Within .arg (T.pair (env j) outer) (env j) 2 := Within.arg
  have wrote := TreeIO.writes (input j) [] .nil
  rw [List.append_nil] at wrote
  change Within _ _ (cells (bits (TreeIO.word (input j)))) (40*TreeIO.width (input j)+16)
  rw [Walk.cells_bits]
  exact (Within.app Within.literal (a.left.mk Within.literal) wrote).mono (by omega)

private theorem emitter : Emits input context room output context := by
  have base : Fast env room env := Fast.input
  have w : Num env room Job.width :=
    Num.of_small (Small.scale.mono (fun j=>by unfold room; omega)) base.right
  have keyBits := Packing.low_fast parent w
    (Small.scale.mono (fun j=>by unfold room; omega)) Job.fits
  have tail := Packing.append (a:=fun j : Job=>bits (TreeIO.word (input j))) (by
    simpa only [bits,List.length_map,TreeIO.width] using
      (Small.scale.mono (fun j : Job=>show TreeIO.width (input j) ≤ room j by unfold room; omega)))
    data (Fast.const (cells [.last]))
  have full := Packing.append (a:=fun j=>bits (low (key j.certificate) j.width))
    (by simpa [bits,low] using (Small.scale.mono (fun j : Job=>show j.width ≤ room j by unfold room; omega)))
    keyBits (Packing.cons .mark (Packing.cons .sep tail))
  have either := BitYProbeCount.chooseBit presence full (Fast.const (cells []))
  apply (either.pair base.right).output_eq
  intro j
  cases h : j.certificate <;> simp [output,input,key,numbered,raw,record,h,BitTape.input,BitTape.block,BitTape.stage,
    BitTape.pack,low,high,digits,bits]

def block := Walk.block emitter.code
def price (M n : ℕ) := Walk.price emitter.code (emitter.fee M) n

theorem reached (jobs : List Job) (w M : ℕ)
    (fit : ∀ j∈jobs, j.width=w ∧ room j ≤ M ∧ TreeIO.width (input j) ≤ M ∧
      TreeIO.width (context j) ≤ M ∧ (output j).length ≤ M) :
    block.Exec (Walk.place (batch input jobs) (num w) [])
      (Walk.place (BitTape.input w (rows (jobs.map Job.certificate))) (num w) []) (price M jobs.length) := by
  have ran : block.Exec (Walk.place (batch input jobs) (num w) [])
      (Walk.place (jobs.flatMap output) (num w) []) (price M jobs.length) := by
    apply Walk.Rounds.exec
    apply Walk.all
    intro j mem
    obtain ⟨same,r,x,c,y⟩ := fit j mem
    have step := emitter.step j r x c c y
    simpa only [context,same] using step
  have exactOutput : jobs.flatMap output = BitTape.input w (rows (jobs.map Job.certificate)) := by
    clear ran
    induction jobs with
    | nil => rfl
    | cons j js ih =>
      have head := (fit j List.mem_cons_self).1
      have tail := ih (fun j h=>fit j (List.mem_cons_of_mem _ h))
      rw [List.flatMap_cons,tail]
      have step : rows ((j::js).map Job.certificate) = (numbered j.certificate).toList ++ rows (js.map Job.certificate) := by
        cases h : numbered j.certificate <;> simp [rows,h]
      rw [step]
      unfold output
      rw [head]
      simp [BitTape.input,BitTape.block,List.flatMap_append]
  rw [exactOutput] at ran
  exact ran

end NarrowOddTargetRowsCm

#print axioms NarrowOddTargetRowsCm.reached
