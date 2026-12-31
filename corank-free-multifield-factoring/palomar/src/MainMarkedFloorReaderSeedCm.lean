/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedFloorSeedCm
public import MainFloorPhysicalDebitCm
public import MainHybridFairReaderCm
public import MainStreamedDebitCm

@[expose] public section

/-! Transfer the paid floor mask to the actual Main inner reader
at the exact terminal frame of the saved resident setting. -/
noncomputable section
namespace MainMarkedFloorReaderSeedCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open TenScreenSchedule (A_10 delta_10)
open Wave3GPrivateTenMainInputs (degree law)
open AuxiliaryPrintedScales (height alphabet)
open OriginalFieldLaw
open MainInternalDepthFirst (budgetScale)
open MainStreamedDebitCm (failed)
open BitTape.Private.Entry (Setting)
open RetimedMainCallbackCm (Plan)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 7600000

def Matches {N k n : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (z : PhysicalRootedLaw.Tape) (a : Setting k N) : Prop :=
  ∃ d : a.s.n=n,
    a.s.Q=z.1.1 ∧ a.s.r=z.1.2 ∧ a.s.xs=z.2 ∧ (d ▸ a.s.f)=f z.1.1 z.1.2

theorem floor_mean {N k n q : ℕ} {B : ℚ} (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (c : Plan N) (a : Setting k N) (h j : ℕ) (s : ZMod q)
    (z : PhysicalRootedLaw.Tape) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (exact : Matches f z a) (pos : 0 < N) (floor : c.floor=B)
    (range : q≤2^(c.level (j+1)).bits) (active : 2^(c.level (j+1)).frame.cut < q)
    (terminal : (c.cut (j+1)).next=c.schedule.terminal) :
    (MainHybridFairReaderCm.inner c a (h+1) j q s).mean failed=
      (Wave3GMainFloorExecuted.run (N:=N) (Q:=z.1.1) (r:=z.1.2)
        rh grh B (f z.1.1 z.1.2) s z.2 a.bad).mean Wave3GMainFloorFrame.failure := by
  obtain ⟨d,Q,r,xs,form⟩ := exact
  subst n
  rw [MainHybridFairReaderCm.inner,ite_eq_left range,ite_eq_right (not_le_of_gt active),ite_eq_left terminal,
    MainFloorPhysicalDebitCm.physical_debit rh grh c a s h (j+1) pos]
  change a.s.f=f z.1.1 z.1.2 at form
  rw [floor,form,Q,r,xs]

theorem seed (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : A_10≤(B:ℝ)) (bhi : (B:ℝ)≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q k : ℕ} [Fact q.Prime],n+2=degree N → 2 < q →
    LatePrivateCutoffs.units B N < q → log (q:ℝ)≤(97/100:ℝ)*H N →
    let M := height delta_10 N
    let y := alphabet delta_10 1000 N
    (∀ l : ℕ,l.Prime → l≤y → ¬l∣N) →
    ∀ {g : Polynomial (ZMod 2)},Irreducible g → g.Monic → g.natDegree=n+2 →
    ∀ (family : BaseFamily N n M g) (big : 64≤N.size) (env : 0 < envSize M) (c : Plan N) (h j : ℕ)
      (a : PhysicalRootedLaw.Tape→Setting k N),
    let P := law N B big env
    let f := fun Q r=>family.form Q r
    let R := PhysicalRootedLaw.mark (q:=q) f
    c.floor=B → q≤2^(c.level (j+1)).bits → 2^(c.level (j+1)).frame.cut < q →
    (c.cut (j+1)).next=c.schedule.terminal →
    (∀ z∈P.support,∀ s : ZMod q,R z s → Matches f z (a z)) →
    PhysicalRootedLaw.count P R
      (fun z=>if 1/(budgetScale N:ℝ) < (MainHybridFairReaderCm.inner c (a z.1) (h+1) j q z.2).mean failed then 1 else 0)≤
        (D N)^(-6*IntegerInputScales.B N) := by
  filter_upwards [MainMarkedFloorSeedCm.reached rh grh blo bhi,eventually_gt_atTop 0] with N paid pos
  intro n q k prime deg q2 above qlog M y rough g irr mon bd family big env c h j a P f R
    base range active terminal reached
  have bound := paid deg q2 above qlog rough irr mon bd family big env (fun z=>(a z).bad)
  refine le_trans ?_ bound
  unfold PhysicalRootedLaw.count
  apply le_of_eq
  apply P.congr
  intro z hz
  apply sum_congr rfl
  intro s _
  by_cases mark : R z s
  · rw [ite_eq_left mark,ite_eq_left mark]
    dsimp only
    rw [floor_mean rh grh c (a z) h j s z f (reached z hz s mark) pos base range active terminal]
  · rw [ite_eq_right mark,ite_eq_right mark]

end MainMarkedFloorReaderSeedCm

#print axioms MainMarkedFloorReaderSeedCm.seed
