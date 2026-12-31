/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWinningClosureCm
public import NumericPrivateSharedBootCm
public import NumericPrivateSlotCm

@[expose] public section

/-! The joint experiment only has to replay a winning Boolean leaf.
Keep its full raw output and exact tape cut. Class asks use the numerical
sampler cursor, while a public flip owns exactly one public coin. -/
noncomputable section
namespace CofinalWinningWalkCm

open BitTape BitXCode Filter
open KalaiClassLaw (Reduced)
open AdaptiveClassDraw (Plan ideal)
open scoped Classical

set_option maxRecDepth 35000
set_option maxHeartbeats 6300000
set_option synthInstance.maxSize 140000

abbrev State (I Q : Type) := Q × Store I Cell

/-- The reached scheduler supplies the two physical boundary views. A
public cut avoids class-owned controls, and an ask publishes the class
or endpoint on its designated output registers. -/
structure Ports (I Q E : Type) where
  publicCut : State I Q→List Bool→State I Q→Prop
  sampled : State I Q→E→State I Q→Prop

inductive Winning {I Q E : Type} (rule : Draw.Rule I Cell Q)
    (cursor : FairCursorLaw.Cursor (Option E)) (ports : Ports I Q E) :
    {n : ℕ}→Plan E n→State I Q→List Bool→State I Q→List Bool→List Bool→ℕ→Prop
  | finish (n : ℕ) (m : State I Q) (tail : List Bool) :
      Winning rule cursor ports (.stop (n:=n) true) m tail m [] tail 0
  | silent {n : ℕ} {plan : Plan E n} {m s o : State I Q} {bits used tail : List Bool} {work rest : ℕ}
      (isPublic : ports.publicCut m [] s) (ran : Draw.Runs rule m.1 m.2 s.1 s.2 [] work)
      (next : Winning rule cursor ports plan s bits o used tail rest) :
      Winning rule cursor ports plan m bits o used tail (work+rest)
  | left {n : ℕ} {l r : Plan E n} {m s o : State I Q} {bits used tail : List Bool} {work rest : ℕ}
      (isPublic : ports.publicCut m [false] s) (ran : Draw.Runs rule m.1 m.2 s.1 s.2 [false] work)
      (next : Winning rule cursor ports l s bits o used tail rest) :
      Winning rule cursor ports (.flip l r) m (false::bits) o (false::used) tail (work+rest)
  | right {n : ℕ} {l r : Plan E n} {m s o : State I Q} {bits used tail : List Bool} {work rest : ℕ}
      (isPublic : ports.publicCut m [true] s) (ran : Draw.Runs rule m.1 m.2 s.1 s.2 [true] work)
      (next : Winning rule cursor ports r s bits o used tail rest) :
      Winning rule cursor ports (.flip l r) m (true::bits) o (true::used) tail (work+rest)
  | ask {n : ℕ} {plan : E→Plan E n} {picked : E} {m s o : State I Q}
      {bits consumed after used tail : List Bool} {work rest : ℕ}
      (hit : cursor bits=(some picked,after)) (cut : bits=consumed++after)
      (store : ports.sampled m picked s) (ran : Draw.Runs rule m.1 m.2 s.1 s.2 consumed work)
      (next : Winning rule cursor ports (plan picked) s after o used tail rest) :
      Winning rule cursor ports (.ask plan) m bits o (consumed++used) tail (work+rest)

theorem Winning.exact {I Q E : Type} {rule : Draw.Rule I Cell Q}
    {cursor : FairCursorLaw.Cursor (Option E)} {ports : Ports I Q E} {n : ℕ} {plan : Plan E n}
    {m o : State I Q} {bits used tail : List Bool} {work : ℕ}
    (winning : Winning rule cursor ports plan m bits o used tail work) :
    AdaptiveClassTape.execute cursor plan bits=(true,tail) ∧ bits=used++tail ∧
      Draw.Runs rule m.1 m.2 o.1 o.2 used work := by
  induction winning with
  | finish _ m tail => exact ⟨rfl,rfl,.refl _ _⟩
  | silent _ ran _ ih =>
    exact ⟨ih.1,ih.2.1,by simpa only [List.nil_append] using ran.trans ih.2.2⟩
  | left _ ran _ ih => exact ⟨ih.1,congrArg (List.cons false) ih.2.1,ran.trans ih.2.2⟩
  | right _ ran _ ih => exact ⟨ih.1,congrArg (List.cons true) ih.2.1,ran.trans ih.2.2⟩
  | ask hit cut _ ran _ ih =>
    exact ⟨by simpa only [AdaptiveClassTape.execute,FairCursorLaw.chain,hit,Option.elim_some] using ih.1,
      by rw [cut,ih.2.1,List.append_assoc],ran.trans ih.2.2⟩

/-- The class ask is the checked private call, with output and elapsed
cut lifted to the enclosing raw rule. -/
theorem shared_ask {I Q : Type} {rule : Draw.Rule I Cell Q} {N raw n : ℕ}
    {ports : Ports I Q (Reduced N)}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (ctx : T) (caps : MainPrivateScreenScan.Caps) (seed : Reduced N)
    {plan : Reduced N→Plan (Reduced N) n} {m s o : State I Q}
    {bits after used tail : List Bool} {cost : ℕ}
    (margin : BitXUncut.margin N≤after.length)
    (sample : NumericPrivateDrawCm.cursor rh grh raw N bits=(some seed,after))
    (store : ports.sampled m seed s)
    (lift : ∀ u work,NumericPrivateSharedBootCm.block.Exec
      (TreeIO.state (PrivateSharedBootCm.input N raw ctx caps) true)
      (TreeIO.state (PrivateSharedBootCm.output ctx caps (some seed)) true) u work →
      Draw.Runs rule m.1 m.2 s.1 s.2 u work)
    (next : Winning rule (NumericPrivateDrawCm.cursor rh grh raw N) ports (plan seed) s after o used tail cost) :
    ∃ u work, Winning rule (NumericPrivateDrawCm.cursor rh grh raw N) ports (.ask plan) m bits o
      (u++used) tail (work+cost) := by
  obtain ⟨u,work,cut,ran⟩ := NumericPrivateSharedBootCm.run rh grh odd ctx caps margin sample
  exact ⟨u,work,.ask sample cut store (lift u work ran) next⟩

theorem slot_ask {I Q : Type} {rule : Draw.Rule I Cell Q} {N raw n : ℕ}
    {ports : Ports I Q (Reduced N)} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx=num raw)
    (seed chosen : Reduced N) (caps : MainPrivateScreenScan.Caps) (h b : ℕ)
    (count : MainPrivateScreenScan.Counts) (eligible : count.rows<caps.rows)
    {plan : Reduced N→Plan (Reduced N) n} {m s o : State I Q}
    {bits after used tail : List Bool} {cost : ℕ}
    (margin : BitXUncut.margin N≤after.length)
    (sample : NumericPrivateDrawCm.cursor rh grh raw N bits=(some chosen,after))
    (store : ports.sampled m chosen s)
    (lift : ∀ u work,
      let x := BitTape.Private.Capture.Slot.model N ctx (.ofAccepted seed) caps (h+1) b count
      NumericPrivateSlotCm.block.Exec (TreeIO.state x true)
        (TreeIO.state (BitTape.Private.Capture.Slot.picked x (BitTape.Private.Endpoint.result seed chosen)) true)
        u work → Draw.Runs rule m.1 m.2 s.1 s.2 u work)
    (next : Winning rule (NumericPrivateDrawCm.cursor rh grh raw N) ports (plan chosen) s after o used tail cost) :
    ∃ u work, Winning rule (NumericPrivateDrawCm.cursor rh grh raw N) ports (.ask plan) m bits o
      (u++used) tail (work+cost) := by
  obtain ⟨u,work,cut,ran⟩ := NumericPrivateSlotCm.run rh grh odd installed ctx key seed chosen
    caps h b count eligible margin sample
  exact ⟨u,work,.ask sample cut store (lift u work ran) next⟩

/-- The raw run is enough for the winning bridge. The universal safety
contract belongs to `C` and is independent of this receipt. -/
theorem replay {C : BoundedBatchCm.Checked} {N k raw : ℕ}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {plan : Plan (Reduced N) (raw+1)}
    {ports : Ports (BoundedBatchCm.Internal C.raw) C.raw.PC (Reduced N)}
    {out : Store (BoundedBatchCm.Internal C.raw) Cell} {bits used tail : List Bool} {work : ℕ}
    (walk : Winning C.raw.rule (NumericPrivateDrawCm.cursor rh grh raw N) ports plan
      (C.raw.start,Block.fill C.raw.Aux (BoundedBatchCm.input N k)) bits (C.raw.done,out) used tail work)
    (clock : work≤BitYCutoffCm.f k N) (factor : (C.value out).isSome=true) :
    CofinalWinningClosureCm.Replay C N k bits := by
  obtain ⟨_,cut,ran⟩ := walk.exact
  exact ⟨out,used,tail,work,cut,clock,factor,ran⟩

end CofinalWinningWalkCm

#print axioms CofinalWinningWalkCm.Winning.exact
#print axioms CofinalWinningWalkCm.shared_ask
#print axioms CofinalWinningWalkCm.slot_ask
#print axioms CofinalWinningWalkCm.replay
