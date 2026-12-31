/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's SignedPhysicalPlane.
Copyright (c) 2026 Adam Brown.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Wave3GProjectedGridIntegral
public import Wave3GSignedWindowRectangle

@[expose] public section

noncomputable section
namespace Wave3GProjectedSignedScore

open Filter Finset Real IntegerInputScales GaussianFibres GaussianSlice GaussianMarginals
open SignedCellTransport PhysicalSignedPartition PhysicalSignedCell
open PhysicalArithmeticRectangle ScheduledSignedWindow SignedPhysicalPlane
open SignedPhysicalScore PhysicalPointTest Wave3GProjectedGridIntegral
open scoped Classical Topology
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000

/-- The GRH phases and prepared windows on one of the two projected axes. -/
structure GridCertificate {k h e : ℕ} (kp : 0<k)
    (o : Request e) (N X : ℕ) (Y A J V rate v T vr u₀ Rosc δ S : ℝ) (P₀ : ℕ) where
  hpos : 0<h
  axis : Coordinate k (h*k)
  grid : Grid (h*k)
  K : ℕ
  Kpos : 0<K
  keyA : ℕ
  keyB : ℕ
  keyCoprime : keyB.Coprime K
  divides : K∣k
  phase : ∀i : Slot grid,∀j∈range k,
    ((axis.window grid i).residue (Window.tag kp j)).gcd K=SignedPhases.key keyA keyB K j
  windows : ∀i : Slot grid,Prepared (h:=h) (K:=K) (axis.window grid i) kp o
    N Y A J V rate v T vr u₀ Rosc δ S P₀ X

/-- The fixed residual uses its point's grid radius only. -/
def GridCertificate.residual {k h e : ℕ} {kp : 0<k} {o : Request e} {N X P₀ : ℕ}
    {Y A J V rate v T vr u₀ Rosc δ S : ℝ}
    (p : GridCertificate (h:=h) kp o N X Y A J V rate v T vr u₀ Rosc δ S P₀) : ℕ→ℝ :=
  SinglePointResidual.read o h N p.grid.J rate p.grid.X p.grid.r

theorem projected (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (A J V rate : ℝ)
    (az : 0≤A) (jz : 0≤J) (vz : 0≤V) (ratez : 0≤rate) :
    ∃v T vr u₀ C : ℝ,∃P₀ : ℕ,0≤C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ {k h h' e e' X X' : ℕ} (kp : 0<k) (o : Request e) (o' : Request e')
      (Y Y' Rosc δ S ρ τ R L₁ L₂ : ℝ)
      (l : GridCertificate (h:=h) kp o N X Y A J V rate v T vr u₀ Rosc δ S P₀)
      (r : GridCertificate (h:=h') kp o' N X' Y' A J V rate v T vr u₀ Rosc δ S P₀),
    let η := 2*(Real.pi*(10*Rosc*δ/τ^2))
    let q := (D N)^(-8*B N)
    let WL := bound o N X h C V S
    let WR := bound o' N X' h' C V S
    0<X → 0<X' → |ρ|≤1 → 0<τ → τ≤1 → ρ^2+τ^2=1 →
    0≤Rosc → 0≤δ → 0≤R → 0≤L₁ → 0≤L₂ → η≤1/2 → η≤q →
    (PhysicalGeometricCells.node l.grid.X l.grid.r l.grid.J:ℝ)≤L₁ →
    |l.axis.center|+R*l.axis.width≤l.grid.X →
    (PhysicalGeometricCells.node r.grid.X r.grid.r r.grid.J:ℝ)≤L₂ →
    |r.axis.center|+R*r.axis.width≤r.grid.X →
    thetaError (1*l.axis.width/(h*k:ℕ))≤1/2 → thetaError (τ*r.axis.width/(h'*k:ℕ))≤1/2 →
    thetaError (τ*l.axis.width/(h*k:ℕ))≤1/2 → thetaError (1*r.axis.width/(h'*k:ℕ))≤1/2 →
    |FibreWeights.mean (fun p : Tag k => joint (l.axis.axis p.1) (r.axis.axis p.1) ρ τ p.2)
      (fun p => l.residual ((l.axis.origin p.1+((h*k:ℕ):ℤ)*p.2.1).natAbs)*
        r.residual ((r.axis.origin p.1+((h'*k:ℕ):ℤ)*p.2.2).natAbs))|≤74*(WL*WR)*q+
          (64*tail R+8*((h*k:ℕ)+2*L₁)/l.axis.width+8*((h'*k:ℕ)+2*L₂)/r.axis.width) := by
  obtain ⟨v,T,P₀,u₁,actual⟩ := ScheduledSignedWindow.fromRH rh grh A J V rate az jz vz ratez
  obtain ⟨C,cz,rectangle⟩ := Wave3GSignedWindowRectangle.actual grh
  obtain ⟨vr,compare⟩ := RadialReferenceCharge.actual rh
  refine ⟨v,T,vr,max 1 u₁,C,P₀,cz,?_⟩
  filter_upwards [actual,IntegerInputScales.schedule rate] with N physical data
  intro k h h' e e' X X' kp o o' Y Y' Rosc δ S ρ τ R L₁ L₂ l r η q WL WR
    Xp Xp' ρ1 τp τ1 angle Rz δz cut0 L0 L0' half angular xl xu yl yu ax ay bx by₀
  have D1 : 1≤D N := (by norm_num : (1:ℝ)≤8000000).trans data.1
  have B1 := data.2.2.2.2.1
  have Hz : 0≤H N := (pow_nonneg (by linarith only [data.2.1] : 0≤L N) 16).trans data.2.2.2.2.2.2.1
  have pz : 0≤SignedCellNormalization.envelope C V (D N) := by unfold SignedCellNormalization.envelope;positivity
  have qz : 0≤q := rpow_nonneg (zero_le_one.trans D1) _
  have q1 : q≤1 := rpow_le_one_of_one_le_of_nonpos D1 (by linarith only [B1])
  have ηz : 0≤η := by dsimp only [η];positivity
  have WG {e : ℕ} (o : Request e) (X h : ℕ) : 0≤bound o N X h C V S := by
    have z := refNonneg o X h
    unfold bound
    positivity
  have parts {h K e X : ℕ} {Y : ℝ} {w : Window k} {o : Request e}
      (hp : 0<h) (Kp : 0<K) (xp : 0<X)
      (s : Prepared (h:=h) (K:=K) w kp o N Y A J V rate v T vr (max 1 u₁) Rosc δ S P₀ X) :
      ∃b : Bounds w h K (2^e), b.residual=actualResidual s.c N rate ∧
      0≤correctedRef o h s.c.x ∧ 0≤b.eps ∧ b.eps<1 ∧
      b.energy≤(bound o N X h C V S)^2*q ∧ 0≤b.error C ∧ b.error C≤bound o N X h C V S*q ∧
      b.peak≤bound o N X h C V S ∧ 0≤b.absolute C ∧ b.absolute C≤bound o N X h C V S := by
    obtain ⟨p⟩ := physical s.u Y k h K e w s.c ((le_max_right _ _).trans s.lower) kp hp Kp s.sizes
    obtain ⟨low,_,_,en,err0,err,peak,aw0,aw⟩ := SignedCellNormalization.budgets p cz vz ratez Hz B1 D1
      ((le_max_left _ _).trans s.lower) s.sizes.upperIndex
    have refUpper := UnitReferenceCeiling.reference s.c.ask h s.c.x hp (fun j hj =>
      lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (s.sizes.parents j hj).2.2.2.1)
    have radial := compare e X s.c.x h o S s.sizes.size xp s.c.positive s.reference
    rw [s.same] at refUpper low en err peak aw
    have Wle := mul_le_mul_of_nonneg_left (refUpper.2.trans (mul_le_mul_of_nonneg_left radial (Nat.cast_nonneg h.size))) pz
    exact ⟨p.b,p.residual,refUpper.1,p.epsPos,p.epsSmall,
      en.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ low Wle 2) qz),
      err0,err.trans (mul_le_mul_of_nonneg_right Wle qz),peak.trans Wle,aw0,aw.trans Wle⟩
  have ls (i : Slot l.grid) := parts l.hpos l.Kpos Xp (l.windows i)
  have rs (j : Slot r.grid) := parts r.hpos r.Kpos Xp' (r.windows j)
  have node {h K e X : ℕ} {Y : ℝ} {o : Request e} {u : Coordinate k (h*k)} {G : Grid (h*k)}
      (i : Slot G) (s : Prepared (h:=h) (K:=K) (u.window G i) kp o N Y A J V rate v T vr
        (max 1 u₁) Rosc δ S P₀ X) :
      s.c.x=PhysicalGeometricCells.node G.X G.r (i.1.val+1) := by
    have eq := s.c.start
    change PhysicalGeometricCells.node G.X G.r (i.1.val+1)+1=s.c.x+1 at eq
    omega
  have lUnit := SinglePointResidual.unit o h N l.grid.J rate l.grid.X l.grid.r (by
    intro i
    let s : Slot l.grid := (i,true)
    obtain ⟨_,_,p,_⟩ := ls s
    exact node s (l.windows s) ▸ p)
  have rUnit := SinglePointResidual.unit o' h' N r.grid.J rate r.grid.X r.grid.r (by
    intro i
    let s : Slot r.grid := (i,true)
    obtain ⟨_,_,p,_⟩ := rs s
    exact node s (r.windows s) ▸ p)
  apply integral kp l.axis r.axis l.grid r.grid ρ τ R L₁ L₂ (74*(WL*WR)*q) τp angle cut0 L0 L0'
    (by have a := WG o X h; have b := WG o' X' h'; positivity)
    ax ay bx by₀ xl xu yl yu l.residual r.residual lUnit rUnit
  intro i j S'
  obtain ⟨b,br,_,eb,sb,be,be0,bu,bm,_,ba⟩ := ls i
  obtain ⟨d,dr,_,ed,sd,de,de0,du,dm,da0,da⟩ := rs j
  let x := l.axis.window l.grid i
  let y := r.axis.window r.grid j
  have price := PhysicalRectangleBudget.normalized (WG o X h) (WG o' X' h') qz q1 ηz half angular
    be de be0 de0 bm dm bu du da0 ba da
  have cellBound := rectangle k h l.K h' r.K (2^e) (2^e') l.keyA l.keyB r.keyA r.keyB kp x y b d
    ρ τ Rosc δ ρ1 τp τ1 l.Kpos r.Kpos l.divides r.divides l.keyCoprime r.keyCoprime eb sb ed sd
    (by linarith only [half]) (l.windows i).narrow (r.windows j).narrow
    (l.windows i).bounded (r.windows j).bounded (l.phase i) (r.phase j)
  have weights : 0≤∑p∈S',PhysicalSignedCell.G x y ρ τ p :=
    Finset.sum_nonneg (fun _ _ => (exp_pos _).le)
  have scoreEq : (∑p∈S',PhysicalSignedCell.G x y ρ τ p*PhysicalSignedCell.F x y b.residual d.residual p)=
      ∑p∈S',PhysicalSignedCell.G x y ρ τ p*PhysicalSignedCell.F x y l.residual r.residual p := by
    apply sum_congr rfl
    intro p pm
    obtain ⟨a,c⟩ := PhysicalPairResidual.inIntervals kp x y pm
    have eqL := SinglePointResidual.range (l.windows i).c o N rate l.grid i (l.windows i).same rfl rfl _ a
    have eqR := SinglePointResidual.range (r.windows j).c o' N rate r.grid j (r.windows j).same rfl rfl _ c
    rw [PhysicalSignedCell.F,PhysicalSignedCell.F,br,dr]
    change _ = _ * (l.residual (PhysicalSignedCell.read x p.1 p.2.1)*
      r.residual (PhysicalSignedCell.read y p.1 p.2.2))
    rw [GridCertificate.residual,GridCertificate.residual,eqL,eqR]
  dsimp only at cellBound
  rw [show points kp x y=S' from rfl,scoreEq] at cellBound
  exact cellBound.trans (mul_le_mul_of_nonneg_right price weights)

end Wave3GProjectedSignedScore

#print axioms Wave3GProjectedSignedScore.projected
