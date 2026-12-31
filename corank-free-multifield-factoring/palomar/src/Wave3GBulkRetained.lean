/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GRationalNearGuard
public import Wave3GCollisionRate
public import Wave3GBulkMass

@[expose] public section

noncomputable section
namespace Wave3GBulkRetained

open Real Finset Filter IntegerInputScales Coppersmith CoppersmithUnaryPeeling
open AuxiliaryPrintedScales FifthIncoming FifthChildRationalGrid Wave3GAncestorCofactor
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology
set_option maxHeartbeats 400000
set_option maxRecDepth 14000

/-- The actual bulk candidates kept after both source-dependent tests. -/
def retained (S : Finset (ℕ×ℕ)) (v : ℕ×ℕ) (upper : Finset ℕ) (q : ℕ) (δ : ℝ) : Finset (ℕ×ℕ) :=
  S \ ((S.filter (fun w => ∃p∈upper,(p:ℤ)∣determinant v w/(q:ℤ))) ∪
    (S.filter (fun w => |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|≤δ)))

theorem retained_support (S : Finset (ℕ×ℕ)) (v : ℕ×ℕ) (upper : Finset ℕ) (q : ℕ) (δ : ℝ)
    (w : ℕ×ℕ) (hw : w∈retained S v upper q δ) :
    w∈S ∧ (∀p∈upper,¬(p:ℤ)∣determinant v w/(q:ℤ)) ∧
      δ< |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| := by
  obtain ⟨h,no⟩ := mem_sdiff.mp hw
  refine ⟨h,fun p hp d => no (mem_union_left _ (mem_filter.mpr ⟨h,p,hp,d⟩)),?_⟩
  exact lt_of_not_ge (fun s => no (mem_union_right _ (mem_filter.mpr ⟨h,s⟩)))

/-- At the actual peeling scales the large-factor determinant loss
and the coarse-grid center loss preserve a quarter of the rational
reference. -/
theorem actual {B margin : ℝ} {s : PeelingStepR}
    (close : b_copp<B) (Bcap : B≤24/25) (mp : 0 < margin) (incoming : B ≤ s.pLo)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s)
    (Cprime Cgrid Ccell : ℝ) (Cprime0 : 0<Cprime) :
    ∀ᶠ N : ℕ in atTop,∀ (q Q r : ℕ) [Fact q.Prime],
      let W := (s.pHi+B)/2
      let a := B-eta_copp
      let y := alphabet kappa_u s.pLo N
      let M := height kappa_u N
      let V := alphabet kappa_u B N
      let A := alphabet kappa_u W N
      let cut := alphabet kappa_u a N
      let j := N.size^3
      let δ := 1/(N.size:ℝ)^4
      let m := childReference q y M V
      let ε := min (margin/48) (1/100)
      ∀(label : ZMod q), Q∈fieldPrimes M → r∈offsets M → admissible q Q r label →
      let S := childBox q y M V Q r label
      exp ((2*B-s.a1-1/(3*kappa_u*s.pLo)-ε)*H N)≤ m →
      (∀ (i k : ℕ),i∈range j → k∈range j →
        cellReference q y j M V Q i k+cellAllowance Cgrid q j M V Q i
          (RationalGridEnergy.cell (childDenominatorsAt q V) (bkey j V) k)≤Ccell*m/(j:ℝ)^2) →
      sumErrors Cgrid q y j M V Q r label≤ m^2/(j:ℝ)^4 →
      m/2≤(S.card:ℝ) →
      ∀v : ℕ×ℕ,0<v.2 → v.1.Coprime v.2 → v.1≤A ∧ v.2≤A → V≤2*v.2 →
      cut≤q → (∀w∈S,w.1≤V ∧ w.2≤V) → (∀w∈S,(q:ℤ)∣determinant v w) →
      ∀upper : Finset ℕ,(∀p∈upper,cut≤p) → (upper.card:ℝ)≤Cprime*D N →
      m/4≤((retained S v upper q δ).card:ℝ) := by
  let W := (s.pHi+B)/2
  let a := B-eta_copp
  let ε := min (margin/48) (1/100)
  have εp : 0<ε := lt_min (by positivity) (by norm_num)
  have es : ε≤1/100 := min_le_right _ _
  have em : ε≤ margin/48 := min_le_left _ _
  have ⟨src,bulk⟩ := Wave3GPeelingRanges.peelingFits close Bcap mp.le (es.trans (by norm_num)) incoming valid
  have Wp := (by norm_num : (0:ℝ)<1/2).trans src.widthLow
  have Bp := (by norm_num : (0:ℝ)<1/2).trans bulk.widthLow
  have ap := (by norm_num : (0:ℝ)<1/2).trans bulk.cutoffLow
  have κp := (by norm_num : (0:ℝ)<1).trans bulk.kappaLow
  have hz : 0≤W+B-2*a := by
    obtain ⟨_,p,_,_,_,_,_,_,_,_,_,_⟩ := valid
    dsimp only [W,a]
    linarith only [incoming,p,eta_copp_pos]
  have room := Wave3GCollisionBudget.collisionRateRoom close Bcap mp.le incoming valid
  change W+B-2*a+1/10≤2*B-s.a1-1/(3*kappa_u*s.pLo) at room
  filter_upwards [Wave3GCollisionRate.eventualCharge κp Wp Bp ap Cprime0 εp hz,
    timeTop.eventually_ge_atTop (max (log 8/(margin/2)) (log 8/(1/20:ℝ))),
    timeTop.eventually_ge_atTop 0,InputDegreeScale.sizeTop.eventually_ge_atTop
      (max 3 ⌈1664*(Ccell+1)^2⌉₊)] with N collision pay H0 jb
  intro q Q r prime W' a' y M V A cut j δ m ε' label hQ hr hs S mR cell good full
    v vb vp vA width qcut bounds mark upper all card
  let Dropped := S.filter (fun w => ∃p∈upper,(p:ℤ)∣determinant v w/(q:ℤ))
  let Close := S.filter (fun w => |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|≤δ)
  have j3 : 3≤N.size := (le_max_left _ _).trans jb
  have jP : 0<j := Nat.pow_pos ((by decide : 0<3).trans_le j3)
  have mpow : 1664*(Ccell+1)^2≤(j:ℝ) := by
    have exact := (Nat.le_ceil (1664*(Ccell+1)^2)).trans (Nat.cast_le.mpr ((le_max_right _ _).trans jb))
    exact exact.trans (by rw [Nat.cast_pow]; exact le_self_pow₀ (by exact_mod_cast (show 1≤N.size by omega)) (by decide))
  have m8 : 8≤ m := by
    obtain ⟨p0,_,_,_,_,_,_,_,aBound,_,_,_⟩ := valid
    have rate : 0≤(1/kappa_u+kappa_u*B)/(3*(B-eta_copp)) := by positivity
    have sc : margin/2≤2*B-s.a1-1/(3*kappa_u*s.pLo)-ε := by
      linarith only [rate,aBound,em,mp]
    have price : log 8≤(margin/2)*H N := by
      simpa only [mul_comm (H N)] using (div_le_iff₀ (half_pos mp)).mp ((le_max_left _ _).trans pay)
    have ra : log 8≤(2*B-s.a1-1/(3*kappa_u*s.pLo)-ε)*H N :=
      price.trans (mul_le_mul_of_nonneg_right sc H0)
    have ex : (8:ℝ)≤exp ((2*B-s.a1-1/(3*kappa_u*s.pLo)-ε)*H N) :=
      (exp_log (by norm_num : (0:ℝ)<8)).symm.le.trans (exp_le_exp.mpr ra)
    exact ex.trans mR
  have jPos : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<3).trans_le j3)
  have dSep : 2*δ<1/(j:ℝ) := by
    dsimp only [δ,j]
    rw [Nat.cast_pow,show 2*(1/(N.size:ℝ)^4)=2/(N.size:ℝ)^4 by ring,
      div_lt_div_iff₀ (pow_pos jPos _) (pow_pos jPos _),one_mul]
    have b := mul_lt_mul_of_pos_right (show (2:ℝ)<N.size by exact_mod_cast (show 2<N.size by omega))
      (pow_pos jPos 3)
    rwa [show (N.size:ℝ)^4=(N.size:ℝ)*(N.size:ℝ)^3 by ring]
  have closeLost : (Close.card:ℝ)≤ m/8 :=
    Wave3GRationalNearGuard.discard jP (Nat.pow_pos (by decide)) hQ hr label hs S (fun _ h => h)
      Cgrid Ccell m ((v.1:ℝ)/v.2) δ m8 dSep mpow (fun i hi k hk => cell i k hi hk) good
  have detLost : (Dropped.card:ℝ)≤ m/8 := by
    have b := collision v S upper q qcut all card vb vp vA width bounds mark
    change (Dropped.card:ℝ)≤exp ((W+B-2*a+ε)*H N) at b
    change exp ((2*B-s.a1-1/(3*kappa_u*s.pLo)-ε)*H N)≤ m at mR
    apply b.trans
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    rw [mul_comm,←exp_log (by norm_num : (0:ℝ)<8),←exp_add]
    have price := (div_le_iff₀ (by norm_num : (0:ℝ)<1/20)).mp ((le_max_right _ _).trans pay)
    have gap : W+B-2*a+ε+1/20≤2*B-s.a1-1/(3*kappa_u*s.pLo)-ε := by
      linarith only [room,es]
    exact (exp_le_exp.mpr (by linarith only [price,mul_le_mul_of_nonneg_right gap H0])).trans mR
  change m/4≤((S \ (Dropped∪Close)).card:ℝ)
  have d : (S.card:ℝ)≤((S \ (Dropped∪Close)).card:ℝ)+(Dropped∪Close).card := by
    exact_mod_cast card_le_card_sdiff_add_card (s:=S) (t:=Dropped∪Close)
  have c : ((Dropped∪Close).card:ℝ)≤(Dropped.card:ℝ)+Close.card := by
    exact_mod_cast card_union_le (s:=Dropped) (t:=Close)
  linarith only [d,c,full,detLost,closeLost]

end Wave3GBulkRetained

#print axioms Wave3GBulkRetained.actual
