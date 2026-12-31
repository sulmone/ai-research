/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CensoredDrawCm

@[expose] public section

/-! A certified reached raw execution agrees with the real countdown
observer whenever its advertised charge fits the supplied fuel. -/
noncomputable section
namespace ReachedCensoredExecCm

open BitTape

private theorem at_done {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q)
    (done : Q) (fuel : ℕ) (m : Store I Cell) (w : Stream) :
    CensoredDrawCm.observe raw done fuel done m w = ⟨done, m, fuel, []⟩ := by
  cases fuel <;> simp [CensoredDrawCm.observe]

private theorem drop_twice (a b : ℕ) (w : Stream) :
    Fair.drop b (Fair.drop a w) = Fair.drop (a + b) w := by
  funext i
  simp [Fair.drop, Nat.add_assoc]

/-- A raw trace may advertise slack. Charge a witness of its actual
prefix length in steps before observing the untouched suffix. -/
private theorem advance {I Q : Type} [DecidableEq Q] {raw : Draw.Rule I Cell Q} {done : Q}
    (stop : Draw.Stopped raw done) {q r : Q} {m s : Store I Cell} {coins : List Bool} {work : ℕ}
    (run : Draw.Runs raw q m r s coins work) :
    ∀ fuel, work ≤ fuel → ∀ w, Draw.Covers w 0 coins →
      ∃ spent ≤ work,
        CensoredDrawCm.observe raw done fuel q m w =
          let after := CensoredDrawCm.observe raw done (fuel - spent) r s (Fair.drop coins.length w)
          { after with coins := coins ++ after.coins } := by
  induction run with
  | refl q m =>
    intro fuel _ w _
    refine ⟨0, le_rfl, ?_⟩
    have same : Fair.drop 0 w = w := by funext i; simp [Fair.drop]
    simp only [List.length_nil, same, Nat.sub_zero, List.nil_append]
  | @single q m r s coins b step =>
    intro fuel enough w cover
    by_cases returned : q = done
    · subst q
      have idle : Draw.step raw done m b = (done, m, []) := by
        rw [Draw.step, stop (peek m)]
        rfl
      rw [idle] at step
      cases step
      refine ⟨0, by decide, ?_⟩
      have same : Fair.drop 0 w = w := by funext i; simp [Fair.drop]
      simp only [List.length_nil, same, Nat.sub_zero, List.nil_append]
    · have onStream : Draw.step raw q m (w 0) = (r, s, coins) := by
        by_cases reading : (raw q (peek m)).1 = true
        · have actual : [b] = coins := by
            simpa only [Draw.step, reading, ite_true] using congrArg (fun t => t.2.2) step
          rw [← actual] at cover
          have seen : w 0 = b := cover.1
          rw [seen]
          exact step
        · have pure : (raw q (peek m)).1 = false := Bool.eq_false_iff.mpr reading
          simpa only [Draw.step, pure, Bool.false_eq_true, ite_false] using step
      cases fuel with
      | zero => omega
      | succ left =>
        refine ⟨1, le_rfl, ?_⟩
        simp only [CensoredDrawCm.observe, ite_eq_right returned, onStream, Nat.add_sub_cancel]
  | @trans q m r s t u a b front back first second ihFirst ihSecond =>
    intro fuel enough w cover
    obtain ⟨coverFront, coverBack⟩ := Draw.covers_append.mp cover
    obtain ⟨ss, leS, before⟩ := ihFirst fuel (by omega) w coverFront
    have rest : Draw.Covers (Fair.drop front.length w) 0 back := by
      rw [Fair.covers_drop, Nat.add_zero]
      simpa only [Nat.zero_add] using coverBack
    obtain ⟨tt, leT, after⟩ := ihSecond (fuel - ss) (by omega)
      (Fair.drop front.length w) rest
    refine ⟨ss + tt, by omega, ?_⟩
    rw [before]
    simp only [after, List.length_append, drop_twice, Nat.sub_sub, List.append_assoc]
  | mono _ smaller ih =>
    intro fuel enough w cover
    obtain ⟨spent, le, exactRun⟩ := ih fuel (smaller.trans enough) w cover
    exact ⟨spent, le.trans smaller, exactRun⟩

theorem reached {I Q : Type} [DecidableEq Q] {raw : Draw.Rule I Cell Q} {done : Q}
    (stop : Draw.Stopped raw done) {q : Q} {m s : Store I Cell} {coins : List Bool} {work fuel : ℕ}
    (run : Draw.Runs raw q m done s coins work) (enough : work ≤ fuel) (w : Stream)
    (cover : Draw.Covers w 0 coins) :
    ∃ left, CensoredDrawCm.observe raw done fuel q m w = ⟨done, s, left, coins⟩ := by
  obtain ⟨spent, _, received⟩ := advance stop run fuel enough w cover
  exact ⟨fuel - spent, by simpa only [at_done, List.append_nil] using received⟩

end ReachedCensoredExecCm

#print axioms ReachedCensoredExecCm.reached
