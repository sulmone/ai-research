/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideDirectContextBlockCm
public import WideReachedStockLiveCm
public import NativeProbeDeterminantHeight
import all NativeProbeDeterminantHeight

@[expose] public section

/-! Discharge the direct interpreter's physical width guard from the
measured reached row, exact schedule and checked bad-integer bound. -/
noncomputable section
namespace WideDirectResidentBoundCm

open Filter BitTape BitXCode
open TreeIO (width)
open BitTape.Public (Field)
open WideAuxNumericScheduleCm (Rates)
open WideReachedContextCodecCm (Input)
open WideDirectContextBlockCm (mounted)
open BitTape.Private.Source (width_left width_right num_lower)
open NativeInitializedField (Proposal)

set_option maxRecDepth 31000
set_option maxHeartbeats 6000000

def envelope (r : Rates) (x : Input) (L : ℕ) :=
  let c := mounted r x
  3*x.row.N.size+1+(x.row.N.size^3+1)+width x.row.raw+
    (4*c.rational.size+2)+c.field.d+c.field.cost+c.field.size+
    c.field.S.height.size+c.field.S.base.size+c.field.S.tail.length+
    c.field.raw.size+c.field.alg.size+(Field.cand x.row.N).size+L

theorem bound (r : Rates) (x : Input) (L : ℕ)
    (eligible : (WideReachedResidentRowCm.bad x.row).natAbs.size≤x.row.N.size^3+1)
    (levels : ∀ R,(mounted r x).field.Active R →
      R.width.size≤L ∧ R.parent.size≤L ∧ R.child.size≤L)
    (large : ∀ R,(mounted r x).field.Active R → 16≤(mounted r x).field.S.height*R.width) :
    WideDirectCoefficientCm.Ready (mounted r x) (envelope r x L) := by
  let c := mounted r x
  let W := envelope r x L
  let row := x.row.raw.right.left
  have raw : width row≤width x.row.raw :=
    (width_left x.row.raw.right).trans (width_right _)
  have qAt : row.left=num x.row.leaf.Q := x.row.saved.2.1.1.1
  have rAt : row.right.left=num x.row.leaf.r := x.row.saved.2.1.1.2.1
  have qWide : width (num x.row.leaf.Q)≤width x.row.raw := qAt ▸ (width_left row).trans raw
  have rWide : width (num x.row.leaf.r)≤width x.row.raw := rAt ▸
    ((width_left row.right).trans ((width_right row).trans raw))
  have qb := (num_lower x.row.leaf.Q).trans qWide
  have rb := (num_lower x.row.leaf.r).trans rWide
  have savedClosure : width (WideReachedResidentRowCm.closure x.row)≤width x.row.raw :=
    (width_left row.right.right.right).trans
      ((width_right row.right.right).trans ((width_right row.right).trans ((width_right row).trans raw)))
  have cutoff := BitTape.Genus.width_num c.rational
  have key : width c.field.key≤width x.row.raw+(4*c.rational.size+2) := by
    change width (.pair (WideReachedResidentRowCm.closure x.row) (num c.rational))≤_
    rw [TreeIO.pair_width]
    omega
  have Lfit : L≤W := by dsimp only [W,envelope,c]; omega
  apply WideDirectContextBlockCm.ready r x W ?_ (by dsimp only [W,envelope,c]; omega)
  refine ⟨?_,?_,?_,?_,?_,?_,eligible,?_,?_,?_,?_,?_,large,?_,?_,?_,?_⟩
  · dsimp only [W,envelope,c]; omega
  · change c.field.d≤W; dsimp only [W,envelope,c]; omega
  · change width c.field.key≤W; exact key.trans (by dsimp only [W,envelope,c]; omega)
  · change x.row.leaf.Q.size≤W; dsimp only [W,envelope,c]; omega
  · change x.row.leaf.r.size≤W; dsimp only [W,envelope,c]; omega
  · change (WideReachedResidentRowCm.bad x.row).natAbs.size≤W
    exact eligible.trans (by dsimp only [W,envelope,c]; omega)
  · change c.field.cost≤W; dsimp only [W,envelope,c]; omega
  · change c.field.size≤W; dsimp only [W,envelope,c]; omega
  · change c.field.S.height.size≤W; dsimp only [W,envelope,c]; omega
  · change c.field.S.base.size≤W; dsimp only [W,envelope,c]; omega
  · intro R h
    obtain ⟨a,b,d⟩ := levels R h
    exact ⟨a.trans Lfit,b.trans Lfit,d.trans Lfit⟩
  · change c.field.S.tail.length≤W; dsimp only [W,envelope,c]; omega
  · change c.field.raw.size≤W; dsimp only [W,envelope,c]; omega
  · change c.field.alg.size≤W; dsimp only [W,envelope,c]; omega
  · change (Field.cand x.row.N).size≤W; dsimp only [W,envelope,c]; omega

theorem bad_eligible (x : Input) (P : Proposal x.row.N x.row.n) (same : x.row.leaf.field=P.form)
    (large : 64≤x.row.N.size) (coeff : ∀ i,(P.form i).natAbs≤x.row.N) :
    (WideReachedResidentRowCm.bad x.row).natAbs.size≤x.row.N.size^3+1 := by
  have numeric := (RoughReachedSetupData.numbers_exact P (LateUniformProbeFamily.width x.row.N)).1
  have size := Nat.size_le_size (NativeProbeDeterminantHeight.native_D_size P large x.degree coeff)
  rw [Nat.size_pow] at size
  unfold WideReachedResidentRowCm.bad
  rw [same,BitIntegerProbeCursor.numbers_value,numeric]
  exact size

end WideDirectResidentBoundCm

#print axioms WideDirectResidentBoundCm.bound
#print axioms WideDirectResidentBoundCm.bad_eligible
