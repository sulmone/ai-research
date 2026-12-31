/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideGridProbabilityCm
public import AuxiliaryActualRationalLaw
import all AuxiliaryActualRationalLaw

@[expose] public section

/-! The exact rational-carrier upper second moment at the retimed
width and rational cutoff, before the parent root mark. -/
noncomputable section
namespace RetimedWideRationalSecondCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryFieldGeometry AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open AuxiliaryTaggedPopulation (reference)
open scoped Classical BigOperators Topology

set_option maxRecDepth 19500
set_option maxHeartbeats 7400000

def upper {q : ℕ} (p y M V Q : ℕ) (t : ℕ×ZMod q) : ℝ :=
  if 6*reference q p y M V < count q p y M V Q t then 1 else 0

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {d W da A dr T : ℝ} (dp : 0<d) (wp : 0<W) (dap : 0<da) (ap : 0<A) (drp : 0<dr) (tp : 0<T) :
    ∀ᶠ N : ℕ in atTop,∀ (q p : ℕ) [NeZero q],
      let M := height d N
      let V := alphabet d W N
      let y := alphabet da A N
      let m := reference q p y M V
      0<p → p.Coprime q → p≤alphabet dr T N → q≤alphabet dr T N → (q=1 ∨ q.Prime) →
      exp ((1/2:ℝ)*H N)≤ m →
      avg q M (fun Q t=>(count q p y M V Q t)^2)≤40*m^2 ∧
      avg q M (upper (q:=q) p y M V)≤exp (-(1/4:ℝ)*H N) := by
  obtain ⟨C,C0,integrate⟩ := AuxiliaryTaggedEnergy.integrated grh
  let ht := heightTop d dp
  have changeM := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp
    (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [LateAuxiliaryWeightedSieve.overhead d W 1 (1/4) dp wp (by norm_num) (by norm_num),
    ht.eventually_ge_atTop 32,ht.eventually priceSmall,changeM.eventually_ge_atTop (8*C),
    alphabetPower d dr T (1/8) dp drp tp (by norm_num),
    alphabetPower d d W (1/8) dp dp wp (by norm_num),
    LateAuxiliaryWeightedSieve.space d d W dp dp wp,LateAuxiliaryWeightedSieve.space d dr T dp drp tp,
    LateAuxiliaryWeightedSieve.space d da A dp dap ap,timeTop.eventually_ge_atTop (2*log 4),
    timeTop.eventually_ge_atTop 0] with N overhead M32 Mprice cs qs vs Vc cap ac wide H0
  intro q p inst M V y m pp pc pcap qcap kind room
  have sh := max_le (max_le (pcap.trans cap.2) (qcap.trans cap.2)) (max_le ac.2 Vc.2)
  have qp := NeZero.pos q
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have vp : 0<V := Nat.pow_pos (by decide)
  have e : 0<envSize M := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (envLower rh M32 Mprice)
  have m4 : 4≤ m := ((log_le_iff_le_exp (by norm_num : (0:ℝ)<4)).mp
    (by linarith only [wide])).trans room
  have m0 : 0≤ m := (exp_pos _).le.trans room
  have allowed (Q : ℕ) (hQ : Q∈fieldPrimes M) :=
    AuxiliaryFieldAllowance.finite (p:=p) C0 M32 qp vp hQ cs ((Nat.cast_le.mpr qcap).trans qs) vs
  have energy := integrate q p y M V ((by decide : 0<32).trans_le M32) pp kind pc sh
  let fee := exp (-(1/4:ℝ)*H N)
  let L := 4224*log (M:ℝ)*((tops M V p*V).size:ℝ)
  have paid : price q p y M V/(((3*M/4:ℕ):ℝ)*envSize M*q)≤L*m :=
    AuxiliaryTaggedBudget.finite (p:=p) (y:=y) rh qp M32 Mprice Vc.1
  have pr := overhead p
  rw [one_mul] at pr
  have mb := mul_le_mul_of_nonneg_left room (exp_pos (-(1/4:ℝ)*H N)).le
  have eq : fee*exp ((1/2:ℝ)*H N)=exp ((1/4:ℝ)*H N) := by unfold fee; rw [←exp_add]; congr 1; ring
  rw [eq] at mb
  have charged : price q p y M V/(((3*M/4:ℕ):ℝ)*envSize M*q)≤fee*m^2 :=
    paid.trans ((mul_le_mul_of_nonneg_right (pr.trans mb) m0).trans_eq (by unfold fee; ring))
  have fee1 : fee≤1 := exp_le_one_iff.mpr (by linarith only [H0])
  have range := (AuxiliaryActualRationalLaw.finite kind pc M32 e fee1 m4 allowed energy charged).2
  rw [fullMoment pc] at range
  refine ⟨range,?_⟩
  let U := excess C q p y M V
  let den := ((3*M/4:ℕ):ℝ)
  have denP : 0<den := Nat.cast_pos.mpr (by have t : 32≤M := M32; omega)
  have err : avg q M (fun Q t=>(U Q t)^2)≤fee*m^2 := by
    apply le_trans _ charged
    apply (div_le_div_iff₀ (mul_pos e qR) (mul_pos (mul_pos denP e) qR)).mpr
    have b := mul_le_mul_of_nonneg_right energy (mul_pos e qR).le
    exact b.trans_eq' (by unfold U den; ring)
  have per (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) :
      m^2*upper p y M V Q t≤(U Q t)^2 := by
    unfold upper
    split
    · rename_i raised
      let c := OriginalSmoothRationalGrid.reference Q q (tagNumerators q y M V p)
        (AuxiliaryTaggedPopulation.keptDen V q p)
      let z := OriginalSmoothRationalGrid.allowance C Q q (tops M V p) (V+1)
        (AuxiliaryTaggedPopulation.keptDen V q p)
      have cb : c≤4*m := (principal kind M32 hQ (tagNumerators q y M V p) _).2
      have cz : z≤1 := allowed Q hQ
      have leU : |count q p y M V Q t-c|-z≤U Q t := le_max_left _ _
      have hm : m≤U Q t := by linarith only [cb,cz,m4,raised,leU,le_abs_self (count q p y M V Q t-c)]
      simpa only [mul_one] using pow_le_pow_left₀ m0 hm 2
    · exact (mul_zero _).le.trans (sq_nonneg _)
  have tail := (avgMono (q:=q) (M:=M) (fun Q hQ t _=>per Q hQ t)).trans err
  rw [avgScale] at tail
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ((exp_pos _).trans_le room))
  exact tail.trans_eq (mul_comm _ _)

end RetimedWideRationalSecondCm

#print axioms RetimedWideRationalSecondCm.actual
