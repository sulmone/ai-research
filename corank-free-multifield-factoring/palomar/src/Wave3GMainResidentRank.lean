/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GTerminalRank
public import Wave3GMainFloorRational
public import Wave3GMainWidenedRoom
public import Wave3GBulkCandidate

@[expose] public section

noncomputable section
namespace Wave3GMainResidentRank

open Filter Real Finset IntegerInputScales AuxiliaryPrintedScales FifthIncoming FifthChildAlgebra
open TenScreenSchedule Wave3GMainTerminalRoom
open FifthChildRationalPopulation (rankSpace rawBox)
open Wave3GMainWidenedRoom (searchWidth loss)
open Wave3GTerminalRank (rankMean)
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- A fixed resident's successful primitive candidate count pays
the literal padded Main rank word. -/
theorem floor (rh : RiemannHypothesis) {B : ℝ} (blo : A_10≤B) :
    ∀ᶠ N : ℕ in atTop,∀{q Q r : ℕ} [Fact q.Prime],
      let W := searchWidth B
      let V := alphabet delta_10 W N
      let M := height delta_10 N
      let y := alphabet delta_10 1000 N
      alphabet delta_10 (94/100) N≤q → log (q:ℝ)≤(97/100)*H N →
      Q∈fieldPrimes M → r∈offsets M →
      ∀(label : ZMod q),admissible q Q r label →
      ∀(G : Finset (ℕ×ℕ)) (pay : Option (ℕ×ℕ)→ℝ),
      G⊆childBox q y M V Q r label →
      (childReference q y M V/4)*
          exp (-(((1/delta_10+delta_10*W+mainNoiseRate)/(3*B)+1/1000)*H N))≤(G.card:ℝ) →
      (∀w,0≤pay w) → (∀w∈G,1≤pay (some w)) →
      (1/24)*exp (-((loss B 1000+2/1000)*H N))≤rankMean q M V Q r label pay := by
  have δp : 0<delta_10 := by norm_num [delta_10]
  have Bp : 0<B := (by norm_num [A_10] : 0<A_10).trans_le blo
  have Wp : (1/2:ℝ)<searchWidth B := by
    unfold searchWidth
    norm_num [A_10] at blo
    linarith only [blo]
  have ref := Wave3GTerminalRank.relative_reference rh (d:=delta_10) (W:=searchWidth B) (A:=1000)
    (Q:=94/100) (ε:=1/1000) δp ((by norm_num : (0:ℝ)<1/2).trans Wp)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [delta_10])
  filter_upwards [ref,(alphabetScale delta_10 (searchWidth B) δp ((by norm_num : (0:ℝ)<1/2).trans Wp)).eventually
      (lt_mem_nhds Wp),(AuxiliaryFieldGeometry.heightTop delta_10 δp).eventually_ge_atTop 16,
    timeTop.eventually_gt_atTop 0] with N rational width HM Hp
  intro q Q r prime W V M y qlo qlog hQ hr s hs G pay sub count p0 p1
  have qp : 0<q := prime.out.pos
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have Vp : 0<V := Nat.pow_pos (by decide)
  have VR : 0<(V:ℝ) := Nat.cast_pos.mpr Vp
  have width' : (1/2:ℝ)*H N<log (V:ℝ) := (lt_div_iff₀ Hp).mp width
  have qV : (q:ℝ)≤(V:ℝ)^2 := by
    apply (log_le_log_iff qR (sq_pos_of_pos VR)).mp
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [qlog,width',Hp]
  let R := rankSpace (rawBox q M V Q r s).card
  let C := (V:ℝ)^2/q
  let d := 1/delta_10/(3*1000)
  let ℓ := (1/delta_10+delta_10*W+mainNoiseRate)/(3*B)
  have C1 : 1≤C := (le_div_iff₀ qR).mpr (by simpa only [one_mul] using qV)
  have Cp : 0<C := zero_lt_one.trans_le C1
  have countR : C*exp (-((d+1/1000)*H N))≤childReference q y M V := by
    rw [Wave3GMainFloorRational.reference prime.out]
    exact rational q prime.out qlo
  have cP : 0<(G.card:ℝ) :=
    (mul_pos (div_pos ((mul_pos Cp (exp_pos _)).trans_le countR) (by norm_num)) (exp_pos _)).trans_le count
  have Gn : G.Nonempty := card_pos.mp (Nat.cast_pos.mp cP)
  obtain ⟨v,hv⟩ := Gn
  have source (w : ℕ×ℕ) (hw : w∈G) : w∈rawBox q M V Q r s := by
    apply AuxiliaryRawRank.internalSubset s hQ hr
    rw [←Wave3GMainFloorRational.points hQ hr s hs]
    exact sub hw
  have prim : v.1.Coprime v.2 := (pointData s hQ hr (sub hv)).primitive
  have rank := AuxiliaryRawRank.rankBound qp s (source v hv) prim
  have Rp : 0<(R:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have bound : (R:ℝ)≤6*C := by
    have cast : (R:ℝ)≤4*((V^2/q:ℕ):ℝ)+2 := by exact_mod_cast rank
    have div : ((V^2/q:ℕ):ℝ)≤C := by
      apply (le_div_iff₀ qR).mpr
      exact_mod_cast Nat.div_mul_le_self (V^2) q
    linarith only [cast,div,C1]
  have fit : 16≤M*V := HM.trans (Nat.le_mul_of_pos_right _ Vp)
  have raw := Wave3GTerminalRank.decoded_floor s qp hQ hr fit G (fun _ hw => source _ hw)
    1 pay p0 p1
  rw [one_mul] at raw
  apply le_trans _ raw
  apply (le_div_iff₀ Rp).mpr
  have lower : (C/4)*exp (-((d+ℓ+2/1000)*H N))≤(G.card:ℝ) := by
    calc
      _ = (C*exp (-((d+1/1000)*H N))/4)*exp (-((ℓ+1/1000)*H N)) := by
        rw [show -((d+ℓ+2/1000)*H N)= -((d+1/1000)*H N)+ -((ℓ+1/1000)*H N) by ring,exp_add]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right countR (by norm_num))
        (exp_pos _).le).trans count
  have dl : d+ℓ=loss B 1000 := by
    unfold d ℓ loss
    change 1/delta_10/(3*1000)+(1/delta_10+delta_10*W+mainNoiseRate)/(3*B)=
      1/(3*delta_10*1000)+(1/delta_10+delta_10*W+mainNoiseRate)/(3*B)
    rw [div_div]
    ring
  calc
    _ ≤ ((1/24)*exp (-((loss B 1000+2/1000)*H N)))*(6*C) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = (C/4)*exp (-((d+ℓ+2/1000)*H N)) := by rw [dl];ring
    _ ≤ _ := lower

theorem hit_count {n q y M V Q r cut : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (s : ZMod q) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (x : Fin (n+2)→ℤ) (root : x∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s) :
    let S := childBox q y M V Q r s
    let G := S.filter (fun w => ScalarPopulations.hit cut q
      (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w x).natAbs)
    (G.card:ℝ)=∑w∈S,ScalarPopulations.ordinary cut (FifthChildPointCase.value q Q r f w x) := by
  intro S G
  rw [show (G.card:ℝ)=∑i∈G,(1:ℝ) by simp]
  unfold G
  rw [sum_filter]
  apply sum_congr rfl
  intro w hw
  have data := pointData s hQ hr hw
  let A := FifthIncoming.sampledForm Q r f (VectorCoefficientLaw.listed x)
  have h := (FieldIncidences.rootAtSlope A w (Wave3GBulkCandidate.point_unit data)).mpr
    ((Wave3GBulkCandidate.point_slope data).symm ▸ root)
  have mark : q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w x).natAbs := h
  have markI : (q:ℤ)∣Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w x :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr mark)
  change (if ScalarPopulations.hit cut q (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w x).natAbs
    then (1:ℝ) else 0)=_
  unfold ScalarPopulations.ordinary FifthChildPointCase.value
  change _=(if SmoothIntervals.smooth cut ((Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w x)/(q:ℤ)).natAbs
    then (1:ℝ) else 0)
  rw [Wave3GExactBulkScore.div_abs q (Fact.out : q.Prime).pos _ markI]
  refine if_congr ?_ rfl rfl
  exact and_iff_right mark

theorem physical (rh : RiemannHypothesis) {B : ℝ} (blo : A_10≤B) :
    ∀ᶠ N : ℕ in atTop,∀{n q Q r cut : ℕ} [Fact q.Prime],
      let W := searchWidth B
      let V := alphabet delta_10 W N
      let M := height delta_10 N
      let y := alphabet delta_10 1000 N
      alphabet delta_10 (94/100) N≤q → log (q:ℝ)≤(97/100)*H N →
      Q∈fieldPrimes M → r∈offsets M →
      ∀(s : ZMod q),admissible q Q r s →
      ∀(f : FieldIncidences.Form (n+2)) (x : Fin (n+2)→ℤ),
      x∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s →
      let S := childBox q y M V Q r s
      let G := S.filter (fun w => ScalarPopulations.hit cut q
        (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w x).natAbs)
      (childReference q y M V/4)*
          exp (-(((1/delta_10+delta_10*W+mainNoiseRate)/(3*B)+1/1000)*H N))≤
          ∑w∈S,ScalarPopulations.ordinary cut (FifthChildPointCase.value q Q r f w x) →
      (1/24)*exp (-((loss B 1000+2/1000)*H N))≤rankMean q M V Q r s
        (fun pay => if ∃w∈G,pay=some w then 1 else 0) := by
  filter_upwards [floor rh blo] with N paid
  intro n q Q r cut prime W V M y qlo qLog hQ hr s hs f x root S G count
  have eq : (G.card:ℝ)=∑w∈S,ScalarPopulations.ordinary cut (FifthChildPointCase.value q Q r f w x) :=
    hit_count f s hQ hr x root (y:=y) (V:=V) (cut:=cut)
  exact paid qlo qLog hQ hr s hs G _ (filter_subset _ _)
    (by rw [eq];exact count) (by intro w;split <;> norm_num)
    (fun w hw => by rw [ite_eq_left ⟨w,hw,rfl⟩])

theorem retry_room {B : ℝ} (blo : A_10≤B) : loss B 1000+2/1000+1/10000≤B := by
  let c := 1/delta_10+delta_10/100+mainNoiseRate
  have cp : 0<c := by norm_num [c,delta_10,mainNoiseRate]
  have bp : 0<B := (by norm_num [A_10] : 0<A_10).trans_le blo
  have dp : 0<delta_10 := by norm_num [delta_10]
  have eq (b : ℝ) (b0 : 0<b) :
      loss b 1000=1/(3*delta_10*1000)+c/(3*b)+delta_10/3 := by
    unfold loss searchWidth c
    field_simp [dp.ne',b0.ne']
    ring
  have comp : loss B 1000≤loss A_10 1000 := by
    rw [eq B bp,eq A_10 (by norm_num [A_10])]
    have h := div_le_div_of_nonneg_left cp.le (by norm_num [A_10] : 0<3*A_10)
      (mul_le_mul_of_nonneg_left blo (by norm_num : (0:ℝ)≤3))
    linarith only [h]
  have cap : loss A_10 1000+2/1000+1/10000≤A_10 := by
    norm_num [loss,searchWidth,delta_10,mainNoiseRate,A_10]
  linarith only [comp,cap,blo]

/-- The retry count on a fixed completed resident pays the literal
rank probability, including the constant denominator loss. -/
theorem retry {B : ℝ} (blo : A_10≤B) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀(k : ℕ) (p : ℝ),p≤1 →
      exp ((B-1/20000)*H N)≤(k:ℝ) →
      (1/24)*exp (-((loss B 1000+2/1000)*H N))≤p →
      (1-p)^k≤exp (-(K*H N)) := by
  let γ : ℝ := 1/20000
  have γp : 0<γ := by norm_num [γ]
  have room := retry_room blo
  filter_upwards [timeTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop (48*K/γ^2)]
    with N Hp Hk
  intro k p p1 kFloor pFloor
  have p0 := (mul_pos (by norm_num) (exp_pos _)).le.trans pFloor
  have g : exp (γ*H N)/24≤(k:ℝ)*p := by
    have ex : exp (γ*H N)≤exp ((B-γ)*H N)*exp (-((loss B 1000+2/1000)*H N)) := by
      rw [←exp_add,exp_le_exp]
      have pay := mul_le_mul_of_nonneg_right room Hp.le
      dsimp only [γ]
      linarith only [pay]
    have h := div_le_div_of_nonneg_right ex (by norm_num : (0:ℝ)≤24)
    calc
      _ ≤ _ := h
      _ = exp ((B-γ)*H N)*((1/24)*exp (-((loss B 1000+2/1000)*H N))) := by ring
      _ ≤ _ := mul_le_mul kFloor pFloor (by positivity) (Nat.cast_nonneg _)
  have growth : K*H N≤exp (γ*H N)/24 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<24)).mpr
    have k := (div_le_iff₀ (sq_pos_of_pos γp)).mp Hk
    have paid := mul_le_mul_of_nonneg_right k Hp.le
    have quad := quadratic_le_exp_of_nonneg (mul_nonneg γp.le Hp.le)
    have p : K*H N*24≤(γ*H N)^2/2 := by
      rw [show K*H N*24=(48*K*H N)/2 by ring]
      exact div_le_div_of_nonneg_right (paid.trans_eq (by ring)) (by norm_num)
    exact p.trans ((le_add_of_nonneg_left (add_nonneg zero_le_one (mul_nonneg γp.le Hp.le))).trans quad)
  have each : 1-p≤exp (-p) := by linarith only [add_one_le_exp (-p)]
  calc
    _ ≤ (exp (-p))^k := pow_le_pow_left₀ (sub_nonneg.mpr p1) each _
    _ ≤ _ := by
      rw [←exp_nat_mul,exp_le_exp]
      linarith only [growth.trans g]

end Wave3GMainResidentRank

#print axioms Wave3GMainResidentRank.floor
#print axioms Wave3GMainResidentRank.retry_room
#print axioms Wave3GMainResidentRank.retry
#print axioms Wave3GMainResidentRank.hit_count
#print axioms Wave3GMainResidentRank.physical
