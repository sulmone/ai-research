module

public import BitTapeOrderLiftReady
public import LiteralPublicRootLift
import all BitTapeOrderLiftReady
import all LiteralPublicRootLift

@[expose] public section

noncomputable section

namespace HenselAfterWiedemann

open BitTape LiteralPublicOrder LiteralPublicRootLift BitPublicLiftClock

/-- One field's prepared 2-adic reconstruction packet. Its evaluation
map comes from the chosen root of that field polynomial modulo the input. -/
structure FieldPacket (N : ℕ) where
  modulusWord : Word
  target : Word
  linear : Word
  rootSeed : Word
  inverseSeed : Word
  lifts : ℕ
  positiveDegree : 0 < modulusWord.length
  evaluate : Q modulusWord →+* ZMod N

def FieldPacket.targetValue {N : ℕ} (p : FieldPacket N) : ZMod N :=
  p.evaluate (inOrder p.modulusWord p.target)

def FieldPacket.checkedRoot {N : ℕ} (p : FieldPacket N) : Option (ZMod N) :=
  (seeds p.modulusWord p.target p.lifts p.linear p.rootSeed p.inverseSeed).map
    (fun root => p.evaluate (inOrder p.modulusWord root))

private theorem successful_seed_square {low target w y b root : Word} {t : ℕ}
    (ok : seeds low target t w y b = some root) : multiply low root root = target := by
  by_cases started : checkSeed low target w y b = true
  · let candidate := branch low target t w y b
    have result : (if multiply low candidate candidate = target then some candidate else none) =
        some root := by
      simpa only [seeds, ite_eq_left started] using ok
    split at result
    · rename_i square
      injection result with same
      exact same ▸ square
    · contradiction
  · simp [seeds, started] at ok

theorem FieldPacket.checkedRoot_square {N : ℕ} {p : FieldPacket N} {root : ZMod N}
    (ok : p.checkedRoot = some root) : root ^ 2 = p.targetValue := by
  obtain ⟨word, seed, rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold FieldPacket.targetValue
  rw [← map_pow, pow_two, ← multiply_order _ _ _ p.positiveDegree, successful_seed_square seed]

def checkedProduct {N : ℕ} : List (FieldPacket N) → Option (ZMod N)
  | [] => some 1
  | packet :: rest => do
    let root ← packet.checkedRoot
    let tail ← checkedProduct rest
    pure (root * tail)

theorem checkedProduct_square {N : ℕ} {packets : List (FieldPacket N)} {root : ZMod N}
    (ok : checkedProduct packets = some root) :
    root ^ 2 = (packets.map FieldPacket.targetValue).prod := by
  induction packets generalizing root with
  | nil =>
    simp [checkedProduct] at ok
    simp [← ok]
  | cons packet rest ih =>
    obtain ⟨value, value_ok, tail_ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, verified_tail, done⟩ := Option.bind_eq_some_iff.mp tail_ok
    injection done with result
    subst root
    rw [List.map_cons, List.prod_cons, mul_pow, FieldPacket.checkedRoot_square value_ok,
      ih verified_tail]

open BitTape.Order.Lift in
/-- Physical lifting uses the production signed-arithmetic tape program.
The lift output supplies the coefficient vector for the checked branch. -/
theorem physical_lift {N : ℕ} (p : FieldPacket N) (A : ℕ)
    (targetWidth : p.target.length = p.modulusWord.length)
    (linearWidth : p.linear.length = p.modulusWord.length)
    (rootWidth : p.rootSeed.length = p.modulusWord.length)
    (inverseWidth : p.inverseSeed.length = p.modulusWord.length) :
    let c := coefficientDiv 4 (sub p.target (multiply p.modulusWord p.linear p.linear))
    let initial : Triple := (2, p.rootSeed, p.inverseSeed)
    let lift := iterateRun A p.modulusWord p.linear c p.lifts initial
    (block BitTape.Order.Center.block).Paid
      (publicIn p.modulusWord p.linear c initial (fuel p.lifts))
      (publicIn p.modulusWord p.linear c lift.1 [])
      (2 * price 12 (BitTape.Order.Stream.word p.modulusWord).length
        p.modulusWord.length lift.2) ∧
    branch p.modulusWord p.target p.lifts p.linear p.rootSeed p.inverseSeed =
      add p.linear (scale 2 (coefficientMod lift.1.1 lift.1.2.1)) := by
  intro c initial lift
  have hc : c.length = p.modulusWord.length := by
    change (coefficientDiv 4 (sub p.target (multiply p.modulusWord p.linear p.linear))).length = _
    rw [coefficientDiv, List.length_map, sub, add_length, scale, List.length_map,
      multiply_length _ _ _ p.positiveDegree, targetWidth, max_self]
  refine ⟨ready A p.modulusWord p.linear c p.positiveDegree linearWidth hc
    p.lifts initial (by change (0 : ℤ) < 2; decide) rootWidth inverseWidth, ?_⟩
  unfold lift
  rw [iterate_value]
  rfl

end HenselAfterWiedemann

#print axioms HenselAfterWiedemann.checkedProduct_square
#print axioms HenselAfterWiedemann.physical_lift
