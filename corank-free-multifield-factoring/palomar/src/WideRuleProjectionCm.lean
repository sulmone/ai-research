/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideNarrowHistoryCm
public import OrderedPhysicalPeelCm
public import BitYProbeCountPrime
public import PrivateCompletionDictionaryCm
import all BitYProbeCountPrime

public section

/-! Project only reached successful wide replacements. The rule frame
keeps the original high key. A separate view keeps its actual receipt
for completion gating after narrow descendants are checked. -/
noncomputable section
namespace WideRuleProjectionCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (width)
open WideNarrowReceiptCm (Receipt)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open OrderedPhysicalPeelCm (Rule ruleTree)
open BitYFeasible (Fast Small)

set_option maxRecDepth 28000
set_option maxHeartbeats 2800000

structure Record (N : ℕ) where
  receipt : Receipt N
  replacement : Option (Rule StampedAtom)
  exact : receipt.replacement = replacement.elim .nil (fun z => .pair (ruleTree atomTree z) .nil)

def Record.payload {N : ℕ} (cert : Bool) (r : Record N) :=
  if cert then PrivateCompletionDictionaryCm.record (r.receipt.prime, r.receipt.raw)
  else r.replacement.elim T.nil (ruleTree atomTree)

def Record.segment {N : ℕ} (cert : Bool) (r : Record N) : List Cell :=
  if r.replacement.isSome then Packing.segment (r.payload cert) else []

def Record.width {N : ℕ} (cert : Bool) (r : Record N) :=
  TreeIO.width r.receipt.signed + TreeIO.width (r.payload cert) + 25

@[expose] def Record.archive {N : ℕ} (r : Record N) := r.receipt.signed

private theorem available {N : ℕ} (cert : Bool) :
    Fast (fun r : Record N => .pair r.archive .nil) (Record.width cert)
      (fun r => .bit r.replacement.isSome) := by
  refine ⟨T.branch T.arg.fst.snd (.literal (.bit false)) (.literal (.bit true)), fun _=>7,
    Small.scale.mono (fun r=>by unfold Record.width; omega), ?_⟩
  intro r cap
  have data : Within .arg (.pair (.pair r.archive .nil) cap) (.pair r.archive .nil) 2 := .arg
  have opt : Within T.arg.fst.snd (.pair (.pair r.archive .nil) cap) r.receipt.replacement 4 := data.left.right
  rw [r.exact] at opt
  cases h : r.replacement with
  | none =>
    rw [h] at opt
    simpa [h] using (opt.no (b:=.literal (.bit true)) (Within.literal (y:=T.bit false))).mono (show 4+1+1≤7 by decide)
  | some rule =>
    rw [h] at opt
    simpa [h] using (opt.yes (a:=.literal (.bit false)) (Within.literal (y:=T.bit true))).mono (show 4+1+1≤7 by decide)

private theorem payload {N : ℕ} (cert : Bool) :
    Fast (fun r : Record N => .pair r.archive .nil) (Record.width cert) (Record.payload cert) := by
  cases cert with
  | false =>
    refine ⟨T.arg.fst.snd.fst,fun _=>5,Small.scale.mono (fun r=>by unfold Record.width; omega),?_⟩
    intro r cap
    have data : Within .arg (.pair (.pair r.archive .nil) cap) (.pair r.archive .nil) 2 := .arg
    have opt : Within T.arg.fst.snd (.pair (.pair r.archive .nil) cap) r.receipt.replacement 4 := data.left.right
    rw [r.exact] at opt
    cases h : r.replacement with
    | none =>
      rw [h] at opt
      simpa [Record.payload,h,T.left] using opt.fst
    | some rule =>
      rw [h] at opt
      simpa [Record.payload,h] using opt.left
  | true =>
    refine ⟨T.arg.fst.fst.fst.snd.fst.mk T.arg.fst.fst,fun _=>12,
      Small.scale.mono (fun r=>by unfold Record.width; omega),?_⟩
    intro r cap
    have data : Within .arg (.pair (.pair r.archive .nil) cap) (.pair r.archive .nil) 2 := .arg
    exact (data.left.left.left.right.left.mk data.left.left).mono (by dsimp; decide)

theorem compiler (N : ℕ) (cert : Bool) : Emits (Record.archive (N:=N)) (fun _=>.nil)
    (Record.width cert) (Record.segment cert) (fun _=>.nil) := by
  let r := payload (N:=N) cert
  have room : Small (Record.width (N:=N) cert) (fun x=>width (x.payload cert)) :=
    Small.scale.mono (fun x=>by unfold Record.width; omega)
  have put := Survey.segment_fast r room
  have mapped := (BitYProbeCount.chooseBit (available cert) put (Fast.const .nil)).pair (Fast.const .nil)
  have eq (r : Record N) : Walk.cells (r.segment cert) =
      (if r.replacement.isSome then Walk.cells (Packing.segment (r.payload cert)) else .nil) := by
    unfold Record.segment
    cases r.replacement <;> rfl
  simp only [Emits, eq]
  exact mapped

@[expose] def block (N : ℕ) (cert : Bool) := Walk.block (compiler N cert).code

theorem run {N : ℕ} (cert : Bool) (M : ℕ) (rs : List (Record N))
    (fits : ∀ r∈rs, r.width cert≤M) :
    (block N cert).Exec (Walk.place (batch Record.archive rs) .nil [])
      (Walk.place (rs.flatMap (Record.segment cert)) .nil [])
      (Walk.price (compiler N cert).code ((compiler N cert).fee M) rs.length) := by
  apply Walk.Rounds.exec
  induction rs with
  | nil => exact Walk.Rounds.stop _
  | cons r rs ih =>
    have bound := fits r List.mem_cons_self
    have delta : (r.segment cert).length ≤ M := by
      unfold Record.segment
      split
      · simp only [Packing.segment,List.length_append,TreeIO.tape_len,List.length_singleton]
        unfold Record.width at bound
        omega
      · simp
    have a := (compiler N cert).step r bound
      (by unfold Record.archive; unfold Record.width at bound; omega)
      (by simp only [TreeIO.nil_width]; unfold Record.width at bound; omega)
      (by simp only [TreeIO.nil_width]; unfold Record.width at bound; omega) delta
    simpa only [batch, List.flatMap_cons, List.length_cons] using
      Walk.Rounds.step a (ih fun u h=>fits u (List.mem_cons_of_mem _ h))

end WideRuleProjectionCm

#print axioms WideRuleProjectionCm.run
