/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideEnumeratedContextPlanCm
public import BitYPublicCoeff
public import BitTapePackArchive
import all BitYPublicCoeff
import all BitTapePackArchive

public section

/-! A single literal wide context compiler reads the coefficient
table as data. It uses reached main and wide degrees, and unrolls
exactly twenty-five internal frames. -/
noncomputable section
namespace WideEnumeratedContextCodecCm

open BitTape BitXCode BitYCost BitYFeasible
open BitTape.Packing (fitL fitR by_width)
open TreeIO (width state)
open BitYPublic.Plan (Coeff Line coeffTree lineTree listTree mass)
open BitYSeed (Bounded)
open BitYPublic.Mounted (quotas)
open WideEnumeratedContextPlanCm (Table table value atFrame internal internal_value)
open WideAuxNumericScheduleCm (Rates)

set_option maxRecDepth 35500
set_option maxHeartbeats 7700000

structure Input where
  resident : WideReachedContextCodecCm.Input
  rates : Rates

@[expose] def input (x : Input) : T :=
  .pair (WideReachedContextCodecCm.input x.resident) (table x.rates).tree

@[expose] def output (x : Input) := WideReachedContextCodecCm.output x.rates x.resident

@[expose] def lineMass (c : Line) := mass c.1+mass c.2.1+mass c.2.2

@[expose] def tableMass (t : Table) :=
  mass t.inverse+mass t.rational+lineMass t.first+(t.tail.map lineMass).sum

@[expose] def room (x : Input) := width (input x)+tableMass (table x.rates)

private theorem entry_mass (v : Line) (xs : List Line) (mem : v∈xs) :
    lineMass v≤(xs.map lineMass).sum := by
  induction xs with
  | nil => cases mem
  | cons a rest ih =>
    rcases List.mem_cons.mp mem with h|h
    · subst a; exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

private theorem valueFast {S : Type} {e : S → T} {w mt ut : S → ℕ} {c : S → Coeff}
    (m : Bounded e w mt) (u : Bounded e w ut)
    (read : Fast e w (fun s=>coeffTree (c s))) (fits : Small w (fun s=>mass (c s))) :
    Num e w (fun s=>2^((((c s).1*mt s+(c s).2.1*ut s)+(c s).2.2-1)/(c s).2.2)) := by
  have a : Bounded e w (fun s=>(c s).1) := by
    have sm := fits.mono (fun s=>show (c s).1 ≤ mass (c s) by unfold mass; omega)
    exact ⟨Num.of_small sm read.left,sm⟩
  have b : Bounded e w (fun s=>(c s).2.1) := by
    have sm := fits.mono (fun s=>show (c s).2.1 ≤ mass (c s) by unfold mass; omega)
    exact ⟨Num.of_small sm read.right.left,sm⟩
  have d : Bounded e w (fun s=>(c s).2.2) := by
    have sm := fits.mono (fun s=>show (c s).2.2 ≤ mass (c s) by unfold mass; omega)
    exact ⟨Num.of_small sm read.right.right,sm⟩
  have numerator := ((a.mul m).add (b.mul u)).add d
  exact ((numerator.sub (.const 1)).div d.num).power

private theorem readValue {e : Input → T} {c : Input → Coeff}
    (m : Bounded e room (fun s=>FifthWindowCase.timeBits s.resident.row.N))
    (u : Bounded e room (fun s=>(s.resident.row.n+2)*s.resident.row.N.size.size))
    (read : Fast e room (fun x=>coeffTree (c x))) (fits : Small room (fun x=>mass (c x))) :
    Num e room (fun x=>value x.resident.row.N (x.resident.row.n+2) (c x)) := by
  refine (valueFast (c:=c) m u read fits).eq ?_
  intro s
  unfold value FifthWindowCase.timeBits
  simp only [BitSeedSelection.IntegerSchedule.mainDegree_eq s.resident.live,Nat.add_mul,Nat.mul_assoc]

private theorem readLine {e : Input → T} {c : Input → Line}
    (m : Bounded e room (fun s=>FifthWindowCase.timeBits s.resident.row.N))
    (u : Bounded e room (fun s=>(s.resident.row.n+2)*s.resident.row.N.size.size))
    (read : Fast e room (fun x=>lineTree (c x))) (fits : Small room (fun x=>lineMass (c x))) :
    Fast e room (fun x=>Public.level (atFrame x.resident.row.N (x.resident.row.n+2) (c x))) := by
  have a := readValue (c:=fun s=>(c s).1) m u read.left
    (fits.mono (fun s=>show mass (c s).1≤lineMass (c s) by unfold lineMass; omega))
  have b := readValue (c:=fun s=>(c s).2.1) m u read.right.left
    (fits.mono (fun s=>show mass (c s).2.1≤lineMass (c s) by unfold lineMass; omega))
  have d := readValue (c:=fun s=>(c s).2.2) m u read.right.right
    (fits.mono (fun s=>show mass (c s).2.2≤lineMass (c s) by unfold lineMass; omega))
  exact a.fast.pair (b.fast.pair d.fast)

private theorem readRows {e : Input → T} (c : Input → Fin 25 → Line) (is : List (Fin 25))
    (m : Bounded e room (fun s=>FifthWindowCase.timeBits s.resident.row.N))
    (u : Bounded e room (fun s=>(s.resident.row.n+2)*s.resident.row.N.size.size))
    (read : Fast e room (fun x=>listTree (is.map (c x))))
    (fits : ∀ i∈is,Small room (fun x=>lineMass (c x i))) :
    Fast e room (fun x=>Public.levels (is.map (fun i=>atFrame x.resident.row.N (x.resident.row.n+2) (c x i)))) := by
  induction is with
  | nil => exact .const .nil
  | cons i is ih =>
    exact (readLine (c:=fun x=>c x i) m u read.left (fits i List.mem_cons_self)).pair
      (ih read.right (fun j h=>fits j (List.mem_cons_of_mem _ h)))

private def lineAt (x : Input) := internal x.rates

private theorem shape : Fast input room output := by
  have source : Fast input room input := Fast.input
  have space : Small room (fun x=>width (input x)) := Small.scale.mono (fun x=>Nat.le_add_right _ _)
  have old := source.left
  have ordinal := old.left
  have occurrence := old.right.left
  have payload := old.right.right.left
  have height := old.right.right.right
  have payloadSize := fitL (fitR (fitR (fitL space)))
  have rest := payload.right
  have restSize := fitR payloadSize
  have N : Num input room (fun x=>x.resident.row.N) := by_width rest.left (fitL restSize)
  have d : Num input room (fun x=>x.resident.row.n+2) := by_width rest.right.left (fitL (fitR restSize))
  have positive : ∀ x : Input,0<x.resident.row.N := fun x=>x.resident.live
  let mt : Bounded input room (fun x=>FifthWindowCase.timeBits x.resident.row.N) :=
    ⟨BitYParameters.time_fast N positive,BitYParameters.time_small N positive⟩
  let ut : Bounded input room (fun x=>(x.resident.row.n+2)*x.resident.row.N.size.size) :=
    ⟨d.mul N.size.size,(N.width.mono (fun x=>x.resident.degree)).mul N.width.bits⟩
  have tableFit : Small room (fun x=>tableMass (table x.rates)) :=
    Small.scale.mono (fun x=>Nat.le_add_left _ _)
  have baseFit := tableFit.mono (fun x=>show mass (table x.rates).inverse≤tableMass (table x.rates) by
    unfold tableMass; omega)
  have ratFit := tableFit.mono (fun x=>show mass (table x.rates).rational≤tableMass (table x.rates) by
    unfold tableMass; omega)
  have firstFit := tableFit.mono (fun x=>show lineMass (table x.rates).first≤tableMass (table x.rates) by
    unfold tableMass; omega)
  have base := (readValue (c:=fun x=>(table x.rates).inverse) mt ut source.right.left baseFit).eq fun x=>
    WideEnumeratedContextPlanCm.inverse_value x.rates x.resident.row.N (x.resident.row.n+2) x.resident.live
  have rat := (readValue (c:=fun x=>(table x.rates).rational) mt ut source.right.right.left ratFit).eq fun x=>
    WideEnumeratedContextPlanCm.rational_value x.rates x.resident.row.N (x.resident.row.n+2)
  have first := readLine (c:=fun x=>(table x.rates).first) mt ut source.right.right.right.left firstFit
  have eqFirst (x : Input) :
      atFrame x.resident.row.N (x.resident.row.n+2) (table x.rates).first=
        WideAuxNumericScheduleCm.first x.rates x.resident.row.N (x.resident.row.n+2) :=
    WideEnumeratedContextPlanCm.first_value x.rates _ _ x.resident.live
  simp only [eqFirst] at first
  have rawTail : Fast input room (fun x=>listTree (table x.rates).tail) := source.right.right.right.right
  have encoded : Fast input room (fun x=>listTree ((List.finRange 25).map (lineAt x))) := by
    simpa only [table,lineAt,List.ofFn_eq_map] using rawTail
  have rowsFit (i : Fin 25) (atIndex : i∈List.finRange 25) : Small room (fun x=>lineMass (lineAt x i)) := by
    apply tableFit.mono
    intro x
    have present : lineAt x i∈(table x.rates).tail := by
      change internal x.rates i ∈ List.ofFn (internal x.rates)
      rw [List.ofFn_eq_map]
      exact List.mem_map.mpr ⟨i,atIndex,rfl⟩
    have charged := entry_mass (lineAt x i) (table x.rates).tail present
    unfold tableMass
    omega
  have levels := readRows lineAt (List.finRange 25) mt ut encoded rowsFit
  have eqTail (x : Input) :
      ((List.finRange 25).map (fun i=>atFrame x.resident.row.N (x.resident.row.n+2) (lineAt x i)))=
        (WideAuxNumericScheduleCm.schedule x.rates x.resident.row.N (x.resident.row.n+2) x.resident.row.height).tail := by
    simp only [WideAuxNumericScheduleCm.schedule,List.ofFn_eq_map,lineAt,
      internal_value x.rates x.resident.row.N (x.resident.row.n+2) x.resident.live]
  simp only [eqTail] at levels
  have sourceChild := first.right.right
  have newPayload := (payload.left.pair rat.fast).pair rest
  have repeats : Num input room (fun x=>FifthPrintedRawQuota.repeats x.resident.row.N) :=
    (((Num.const 64).mul ((Num.const 2).pow N.size N.width)).mul (N.size.add (.const 1))).size
  have candidates := (Num.const 128).mul repeats
  have raw := ((Num.const 4096).mul (candidates.add repeats)).mul base
  have algebraic := ((Num.const 4096).mul base).mul repeats
  have counts : Fast input room (fun x=>quotas x.resident.row.N (WideAuxNumericScheduleCm.algebraicBase x.rates x.resident.row.N)) :=
    raw.fast.pair (algebraic.fast.pair candidates.fast)
  have constants := height.pair (base.fast.pair (sourceChild.pair ((N.size.add (.const 1)).fast.pair counts)))
  exact ordinal.pair (occurrence.pair ((newPayload.pair constants).pair (first.pair levels)))

def body : T := BitYSeed.body shape
def program : T := .pair (body.mk (.literal (.bit true))) .nil
def fare (x : Input) := (room x+2)^BitYSeed.exp shape+2

theorem counted (x : Input) : Call program (input x) (.pair (output x) (.bit true)) (fare x) := by
  apply Call.body
  exact ((BitYSeed.priced shape x program).mk Within.literal).mono (by unfold fare; omega)

def block := TreeIO.body program

theorem reached (x : Input) :
    block.Exec (state (input x) true) (state (output x) true)
      (TreeIO.bill program (input x) (output x) true (fare x)) :=
  TreeIO.one (counted x)

end WideEnumeratedContextCodecCm

#print axioms WideEnumeratedContextCodecCm.reached
