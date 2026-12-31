/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapeEpochChance
public import PrintedDovetailRound
import all BitTapeEpochChance
import all PrintedDovetailRound

@[expose] public section

open FairStoppedSuffix.Reader

namespace Wave3FReaderFair

/-- A bounded reader's event on the actual fair bit stream. -/
def event {α : Type*} (r : FairStoppedSuffix.Reader α) (bad : α → Bool) :
    Set BitZFair.Bits :=
  {w | ((r.read (BitZFair.readPrefix r.depth w)).map (fun a => bad a.1)).getD false = true}

theorem fair_probability {α : Type*} (r : FairStoppedSuffix.Reader α) (bad : α → Bool) :
    BitZFair.law.real (event r bad) = r.mean (fun a => if bad a then 1 else 0) := by
  rw [BitTape.Epoch.law_word r.depth _ (fun xs => ((r.read xs).map (fun a => bad a.1)).getD false) (fun _ => Iff.rfl)]
  have h := uniform_suffix r r.depth 0 le_rfl (fun a _ => if bad a then (1 : ℝ) else 0)
  simp only [Nat.add_zero, uniform] at h
  convert h using 1
  apply congrArg (uniform r.depth)
  funext xs
  cases r.read xs <;> simp

theorem ready {α : Type*} (r : FairStoppedSuffix.Reader α) (bits : List Bool)
    (enough : r.depth ≤ bits.length) :
    ∃ o t, r.read bits = some (o,t) := by
  induction r generalizing bits with
  | done o => exact ⟨o,bits,rfl⟩
  | draw z o hz ho =>
    cases bits with
    | nil => simp [depth] at enough
    | cons b bits =>
      simp only [depth, List.length_cons, Nat.succ_le_succ_iff, max_le_iff] at enough
      cases b
      · exact hz bits enough.1
      · exact ho bits enough.2

/-- If opening fails, or a reached probe fails, charge opening once
and the worst probe miss over the reached rows. -/
theorem compose {α β : Type*} (opening : FairStoppedSuffix.Reader α)
    (advance : α → Bool) (probe : α → FairStoppedSuffix.Reader β) (bad : (a : α) → β → Bool)
    (reject : α → Bool) (a b : ℝ) (hb : 0 ≤ b)
    (opens : BitZFair.law.real (event opening reject) ≤ a)
    (probes : ∀ x, advance x = true → BitZFair.law.real (event (probe x) (bad x)) ≤ b) :
    let combined := opening.bind fun x =>
      if advance x then (probe x).bind (fun y => .done (bad x y)) else .done (reject x)
    BitZFair.law.real (event combined id) ≤ a + b := by
  intro combined
  rw [fair_probability]
  change (opening.bind _).mean _ ≤ _
  rw [mean_bind]
  have bound : (opening.mean fun x => if reject x then (1:ℝ) else 0) + b ≤ a + b := by
    rw [←fair_probability]
    linarith only [opens]
  apply le_trans _ bound
  rw [←mean_const opening b, ←mean_add]
  apply PrintedDovetailRound.mean_mono
  intro x
  by_cases h : advance x = true
  · simp only [h, ite_true, mean_bind, mean, id_eq]
    rw [← fair_probability]
    have price := probes x h
    split <;> linarith only [price]
  · rw [ite_eq_right h]
    exact le_add_of_nonneg_right hb

end Wave3FReaderFair

#print axioms Wave3FReaderFair.fair_probability
#print axioms Wave3FReaderFair.compose
