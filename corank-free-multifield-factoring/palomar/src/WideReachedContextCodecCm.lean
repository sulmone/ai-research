/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedResidentRowCm
public import WideAuxJobInputCm
public import BitYPublicPlan
import all BitYPublicPlan

public section

/-! Turn the reached wide field payload into the queue context,
computing every retimed interval and quota numerically. -/
noncomputable section
namespace WideReachedContextCodecCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open TreeIO (width)
open BitTape.Public (Field)
open BitYPublic.Mounted (quotas)
open BitAuxiliaryNumberSchedule (alphabet)
open WideAuxNumericScheduleCm (Rates auxiliary algebraicBase threshold schedule mount)

set_option maxRecDepth 32000
set_option maxHeartbeats 5400000

structure Input where
  rh : RiemannHypothesis
  grh : CharacterAbel.GRH
  row : WideReachedResidentRowCm.Input
  live : 0 < row.N
  degree : row.n+2 ≤ row.N.size

@[expose] def input (x : Input) := WideReachedResidentRowCm.output x.rh x.grh x.row
@[expose] def room (x : Input) := width (input x)
@[expose] def output (r : Rates) (x : Input) :=
  WideAuxJobInputCm.context x.row.ordinal
    (WideAuxSourceCm.mount (mount r (WideReachedResidentRowCm.resident x.rh x.grh x.row)).field x.row.occurrence)

private theorem mixedPower {e : Input → T} {w time : Input → ℕ}
    (t : Num e w time) (small : Small w time) (x δ : ℚ) :
    Num e w (fun i => 2 ^ ⌈x * (time i : ℚ) / δ⌉₊) := by
  let q := max (x / δ) 0
  let n := q.num.toNat
  let d := q.den
  have numerator := (Num.const n).mul t
  have exponent := ((numerator.add (.const d)).sub (.const 1)).div (.const d)
  have smallExponent : Small w (fun i => (n * time i + d - 1) / d) :=
    (((Small.const n).mul small).add (.const d)).mono (fun i =>
      (Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  exact ((Num.const 2).pow exponent smallExponent).eq fun i => by
    rw [BitYPublic.Plan.coeff x δ (time i)]

private theorem shape (r : Rates) : Fast input room (output r) := by
  have read : Fast input room input := Fast.input
  have space : Small room (fun x => width (input x)) := Small.scale
  have ord := read.left
  have occurrence := read.right.left
  have payload := read.right.right.left
  have height := read.right.right.right
  have payloadSize := fitL (fitR (fitR space))
  have rest := payload.right
  have restSize := fitR payloadSize
  have N : Num input room (fun x=>x.row.N) := by_width rest.left (fitL restSize)
  have d : Num input room (fun x=>x.row.n+2) := by_width rest.right.left (fitL (fitR restSize))
  have live : ∀ x : Input,0<x.row.N := Input.live
  have time := BitYParameters.time_fast N live
  have timeSmall := BitYParameters.time_small N live
  have degreeSmall : Small room (fun x => (x.row.n+2)) := N.width.mono Input.degree
  have productSmall : Small room (fun x => (x.row.n+2) * x.row.N.size.size) := degreeSmall.mul N.width.bits
  have aux (z : ℚ) : Num input room (fun x => auxiliary r x.row.N (x.row.n+2) z) :=
    mixedPower (d.mul N.size.size) productSmall z r.degree
  have atBase : Num input room (fun x => algebraicBase r x.row.N) := mixedPower time timeSmall r.base (83/100)
  have cutoff (z : ℚ) : Num input room (fun x => threshold r x.row.N (x.row.n+2) z) := by
    by_cases eq : z = r.base
    · simpa only [threshold,ite_eq_left eq] using atBase
    · simpa only [threshold,ite_eq_right eq] using aux z
  have sourceMax : Num input room (fun x => (WideAuxNumericScheduleCm.first r x.row.N (x.row.n+2)).parent) := by
    apply (mixedPower time timeSmall 1024 (83/100)).eq
    intro x
    change 2 ^ ⌈(1024 : ℚ) * (FifthWindowCase.timeBits x.row.N : ℚ) / (83/100)⌉₊ =
      alphabet x.row.N (BitSeedSelection.IntegerSchedule.mainDegree x.row.N) (83/100) 1024
    rw [alphabet,BitSeedSelection.IntegerSchedule.mainDegree_eq x.live]
    rfl
  have first : Fast input room (fun x => Public.level (WideAuxNumericScheduleCm.first r x.row.N (x.row.n+2))) :=
    (aux r.sourceWidth).fast.pair (sourceMax.fast.pair (cutoff (r.iter 0)).fast)
  have one (i : Fin 25) : Fast input room (fun x => Public.level
      (WideAuxNumericScheduleCm.frame r x.row.N (x.row.n+2) i)) :=
    (aux (r.width (r.iter i))).fast.pair ((cutoff (r.iter i)).fast.pair (cutoff (r.iter (i+1))).fast)
  have many (is : List (Fin 25)) : Fast input room (fun x => Public.levels
      (is.map (fun i => WideAuxNumericScheduleCm.frame r x.row.N (x.row.n+2) i.val))) := by
    induction is with
    | nil => exact .const .nil
    | cons i is ih => exact (one i).pair ih
  have levels : Fast input room (fun x => Public.levels ((schedule r x.row.N (x.row.n+2) x.row.height).tail)) := by
    simpa only [schedule,List.ofFn_eq_map] using many (List.finRange 25)
  have newPayload := (payload.left.pair (aux r.rational).fast).pair rest
  have payloadPower := (Num.const 2).pow N.size N.width
  have repeats : Num input room (fun x => FifthPrintedRawQuota.repeats x.row.N) :=
    (((Num.const 64).mul payloadPower).mul (N.size.add (.const 1))).size
  have candidates := (Num.const 128).mul repeats
  have raw := ((Num.const 4096).mul (candidates.add repeats)).mul atBase
  have algebraic := ((Num.const 4096).mul atBase).mul repeats
  have counts : Fast input room (fun x => quotas x.row.N (algebraicBase r x.row.N)) :=
    raw.fast.pair (algebraic.fast.pair candidates.fast)
  have constants := height.pair (atBase.fast.pair ((cutoff (r.iter 0)).fast.pair
    ((N.size.add (.const 1)).fast.pair counts)))
  exact ord.pair (occurrence.pair ((newPayload.pair constants).pair (first.pair levels)))

def body (r : Rates) := BitYSeed.body (shape r)

def program (r : Rates) := T.pair ((body r).mk (.literal (.bit true))) .nil

def fare (r : Rates) (w : ℕ) := (w+2)^BitYSeed.exp (shape r)+2

theorem mounted (r : Rates) (x : Input) :
    Call (program r) (input x) (.pair (output r x) (.bit true)) (fare r (room x)) := by
  apply Call.body
  exact ((BitYSeed.priced (shape r) x (program r)).mk Within.literal).mono (by unfold fare; omega)


end WideReachedContextCodecCm

#print axioms WideReachedContextCodecCm.mounted
