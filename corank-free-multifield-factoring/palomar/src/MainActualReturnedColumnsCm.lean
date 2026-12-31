module

public import MainHybridRunCm
public import MainHybridReturnedNormCm

@[expose] public section

/-! A single reached Main run returns its physical word and cancels
its high good ideal and norm columns on the original resident field. -/
noncomputable section
namespace MainActualReturnedColumnsCm

open BitTape BitXCode
open BitTape.TreeIO (state width)
open BitTape.Private.Entry (Setting)
open BitTape.Private.Source (outTree)
open MainInternalRequestLoop (Word)
open RetimedMainCallbackCm (Plan)
open MainHybridRunCm (Ready Paid desk fuel)
open MainResidentFloorWorkCm (engine fixed)
open MainReturnedNormFactors (ValidNorm)
open FifthSourcePublicRow (publicColumn)

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

variable {N k S U W : ℕ} {c : Plan N} {a : Setting k N} {cost : ℕ → ℕ → ℕ} {top : ℕ}

theorem reached (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (geometry : MainHybridReturnedNormCm.Geometry c a) {p : ℕ} (prime : p.Prime) (small : p≤N)
    (size : N.size+1≤W) (stack : BitTape.Private.Source.output N (desk N U) (fuel N)≤W)
    (leading : (BitYSetup.Field.Guard.F a.s) (Fin.last (a.s.n+2)) ∣ a.bad)
    {coins tail : List Bool} {word : Word} (hit : MainHybridReaderCm.source c a p coins = some (.row word,tail)) :
    ∃ used, coins=used++tail ∧ width (outTree (.row word : MainInternalChildLoop.Outcome N Word)) ≤ W ∧
      engine.Exec (state (a.rootKey p) true) (state (outTree (.row word : MainInternalChildLoop.Outcome N Word)) false)
        used (top+fixed W (fuel N)) ∧
      (∀ atom ∈ word, ValidNorm (BitYSetup.Field.Guard.F a.s) atom) ∧
      ∀ q : ℕ, q.Prime → LatePrivateCutoffs.units c.floor N < q → ¬ (q : ℤ) ∣ a.bad →
        (∀ s : ZMod q, publicColumn (BitYSetup.Field.Guard.F a.s) word q s = 0) ∧
        (word.map fun z => ((FieldIncidences.norm (BitYSetup.Field.Guard.F a.s) z.point).factorization q : ZMod 2)).sum = 0 := by
  obtain ⟨used,suffix,fit,ran⟩ := MainHybridRunCm.run ready paid prime small size stack hit
  exact ⟨used,suffix,fit,ran,MainHybridReturnedNormCm.source_norm c a geometry prime hit,
    fun q qp high good => MainHybridReturnedNormCm.root_columns c a geometry qp prime high good leading hit⟩

end MainActualReturnedColumnsCm

#print axioms MainActualReturnedColumnsCm.reached
