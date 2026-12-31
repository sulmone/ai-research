/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExactAuxDegreeMountCm
public import Wave3GExactAuxAlphabet

@[expose] public section

/-! Compute the exact auxiliary alphabet with an integer sixth-power
comparison. The bounded search runs through Brown's numerical evaluator. -/
noncomputable section
namespace ExactAuxAlphabetMountCm

open BitTape BitXCode BitYCost BitYFeasible BitYSeek
open BitSeedSelection.IntegerSchedule (firstTrue)
open Wave3GExactAuxAlphabet (enough times width alphabetWord)

set_option maxRecDepth 28000
set_option maxHeartbeats 5800000

variable {S : Type} {e : S → T} {w n a b : S → ℕ}

theorem width_fast (N : Num e w n) (A : Num e w a) (B : Num e w b) :
    Num e w (fun s => width (n s) (a s) (b s)) := by
  have size := N.size.size
  have degree := ExactAuxDegreeMountCm.degree_fast N
  have time := degree.mul size
  let score := fun s j => if enough (a s * times (n s)) (b s * j) then 1 else 0
  have test : scores e w score := by
    intro U r env mid base arg
    let numerator := (((A.bind r base).mul (time.bind r base)).power 6)
    let denominator := (((B.bind r base).mul arg).power 6)
    let high := (Num.const 1076).mul denominator
    let low := (Num.const 81).mul numerator
    let lhs := (high.sub low).power 2
    let rhs := (Num.const 13).mul (((Num.const 128).mul denominator).power 2)
    apply (low.branch high (rhs.branch lhs (.const 1) (.const 0)) (.const 0)).eq
    intro s
    let x := 81 * (a (r s) * times (n (r s)))^6
    let y := 1076 * (b (r s) * mid s)^6
    let z := 13 * (128 * (b (r s) * mid s)^6)^2
    change (if x ≤ y then (if z ≤ (y-x)^2 then 1 else 0) else 0) =
      (if decide (x ≤ y ∧ z ≤ (y-x)^2) = true then 1 else 0)
    simp only [decide_eq_true_eq]
    by_cases h : x ≤ y <;> simp [h]
  have first : Num e w (fun s => score s 0) := test id Fast.input (.const 0)
  have count := (search ((Num.const 3).mul time) test).add (.const 1)
  apply (first.branch (.const 0) count (.const 0)).eq
  intro s
  let u := fun j => enough (a s * times (n s)) (b s * j)
  let t := 3 * times (n s)
  change (if (if u 0 then 1 else 0) ≤ (0:ℕ) then
    PhysicalPrefixRank.seek (score s) 0 t.size 0 t + 1 else 0) = firstTrue t u
  unfold firstTrue
  cases h : u 0 <;> simp [score, u]

theorem width_small (N : Num e w n) :
    Small w (fun s => width (n s) (a s) (b s)) := by
  have size : Small w (fun s => (n s).size.size) := N.width.mono (fun s => Nat.size_le.mpr (Nat.lt_two_pow_self))
  have time := (ExactAuxDegreeMountCm.degree_small N).mul size
  apply (((Small.const 3).mul time).add (.const 1)).mono
  intro s
  let bound := 3 * times (n s)
  let test := fun j => enough (a s * times (n s)) (b s * j)
  change firstTrue bound test ≤ bound + 1
  unfold firstTrue
  split
  · omega
  · rw [←BitYSeek.realize _ (0,bound)]
    exact Nat.succ_le_succ (BitYSeek.small (fun j => if test j then 1 else 0) bound bound.size).1

theorem alphabet_fast (N : Num e w n) (A : Num e w a) (B : Num e w b) :
    Num e w (fun s => alphabetWord (n s) (a s) (b s)) :=
  (Num.const 2).pow (width_fast N A B) (width_small N)

end ExactAuxAlphabetMountCm

#print axioms ExactAuxAlphabetMountCm.alphabet_fast
