/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCensusDensityCm
public import NarrowRationalAverageCm
public import BandCandidateReportsCm

@[expose] public section

/-! Bound the actual smooth rational census across the original
address law, for both a tagged source strip and an ordinary bulk strip. -/
noncomputable section
namespace NarrowRationalCapCm

open Finset Filter Real IntegerInputScales AuxiliaryPrintedScales
open FifthIncoming FifthOwnRationalPopulation
open NarrowRationalAverageCm (carrier quotient)
open scoped Classical Topology

set_option maxRecDepth 29500
set_option maxHeartbeats 5300000

def numerators (y M V p : ℕ) := Nat.smoothNumbersUpTo (tops M V p) (y+1)

theorem survivor {q y M V Q r p : ℕ} {s : ZMod q} {v : ℕ×ℕ} (pp : 0<p)
    (inside : v∈FifthChildRationalPopulation.rawBox q M V Q r s)
    (divides : p∣BandCandidateCm.rational Q r v)
    (smooth : SmoothIntervals.smooth y (BandCandidateCm.rational Q r v/p)) :
    v∈carrier (numerators y M V p) p Q r V := by
  obtain ⟨range,positive,lo,high,tagged,denominator⟩ := mem_filter.mp inside
  have bounds := mem_product.mp range
  have insideDen := mem_Ioc.mp bounds.2
  let n := r*v.2-Q*v.1
  have dvd : p∣n := divides
  have decomp : Q*v.1+p*quotient p Q r v=r*v.2 := by
    change Q*v.1+p*(n/p)=r*v.2
    rw [Nat.mul_div_cancel' dvd,show n=r*v.2-Q*v.1 from rfl,Nat.add_sub_of_le positive.le]
  have bound : quotient p Q r v≤tops M V p := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<8*p)).mpr
    change (n/p)*(8*p)≤M*V
    rw [show (n/p)*(8*p)=8*(p*(n/p)) by ring,Nat.mul_div_cancel' dvd]
    exact high
  have ok : quotient p Q r v∈numerators y M V p :=
    Nat.mem_smoothNumbersUpTo.mpr ⟨bound,smooth⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨bounds.1,mem_Ioc.mpr ⟨by omega,by omega⟩⟩,ok,decomp⟩

theorem mean {y M V p : ℕ} (M8 : 8≤M) (pp : 0<p) (room : 0<envSize M)
    (width : ∀ Q∈fieldPrimes M,V<Q) {f : ℝ} (f0 : 0≤f)
    (smooth : SmoothRatios.Ψ y (tops M V p)≤(tops M V p:ℝ)*f) :
    originalMean M (fun Q r=>(carrier (numerators y M V p) p Q r V).card) ≤
      ((V:ℝ)^2/p)*f := by
  have paid := NarrowRationalAverageCm.original_average (numerators y M V p) p M V room width
  have offsetsLarge : M≤8*(offsets M).card := by
    unfold offsets
    rw [Nat.card_Ioc]
    omega
  have offp : 0<((offsets M).card:ℝ) := by exact_mod_cast (by omega : 0<(offsets M).card)
  have rel : (M:ℝ)≤8*((offsets M).card:ℝ) := by exact_mod_cast offsetsLarge
  have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have z : (tops M V p:ℝ)≤(M:ℝ)*V/(8*p) := by
    simpa only [tops,Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_div_le (m:=M*V) (n:=8*p))
  have numerator : ((numerators y M V p).card:ℝ)≤((M:ℝ)*V/(8*p))*f := by
    exact (show ((numerators y M V p).card:ℝ)≤(tops M V p:ℝ)*f from by
      simpa [numerators,SmoothRatios.Ψ] using smooth).trans (mul_le_mul_of_nonneg_right z f0)
  apply paid.trans
  apply (div_le_iff₀ offp).mpr
  have t := mul_le_mul_of_nonneg_right numerator (Nat.cast_nonneg V)
  have R : 0≤(V:ℝ)^2/p*f := by positivity
  have eq : ((M:ℝ)*V/(8*p))*f*V=((V:ℝ)^2/p*f)*((M:ℝ)/8) := by
    field_simp [p0.ne']
  rw [eq] at t
  exact t.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    (by linarith only [rel])) R)

theorem eventual (rh : RiemannHypothesis) (δ E δa A δr R ε : ℝ)
    (dp : 0<δ) (ep : 0<E) (da : 0<δa) (ap : 0<A) (dr : 0<δr) (rp : 0<R) (slack : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀p : ℕ,0<p → p≤alphabet δr R N →
      let M := height δ N
      let V := alphabet δ E N
      let y := alphabet δa A N
      0<envSize M →
        originalMean M (fun Q r=>(carrier (numerators y M V p) p Q r V).card) ≤
          ((V:ℝ)^2/p)*exp (-((1/δ/(3*A)-ε)*H N)) := by
  filter_upwards [NarrowCensusDensityCm.numerator rh δ E δa A δr R ε dp ep da ap dr rp slack,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_ge_atTop 8,
    LateAuxiliaryWeightedSieve.space δ δ E dp dp ep] with N density height space
  intro p pp pcap M V y room
  have width (Q : ℕ) (hQ : Q∈fieldPrimes M) : V<Q :=
    space.2.trans_lt (fieldPrimeData hQ).2.1
  exact mean height pp room width (exp_pos _).le (density p pp pcap).2

end NarrowRationalCapCm

#print axioms NarrowRationalCapCm.survivor
#print axioms NarrowRationalCapCm.eventual
