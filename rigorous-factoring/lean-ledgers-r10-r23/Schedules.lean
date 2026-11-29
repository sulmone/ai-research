import Schedule
import Round11
import Round12
import Round13
import Round14
import Round15
import Round16
import Round17Small
import Round17
import Round18Small
import Round18
import Round19Original
import Round19
import Round20
import Round21
import Round22
open Ledger
namespace Round11
namespace Consequences
def count : ℕ := 127
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
end Consequences
end Round11
namespace Round12
namespace Consequences
def count : ℕ := 65535
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
end Consequences
end Round12
namespace Round13
namespace Consequences
def count : ℕ := 288230376151711743
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
end Consequences
end Round13
namespace Round14
namespace Consequences
def count : ℕ := 1023
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
end Consequences
end Round14
namespace Round15
namespace Consequences
def count : ℕ := 36893488147419103231
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
end Consequences
end Round15
namespace Round16
namespace Consequences
def count : ℕ := 4095
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
end Consequences
end Round16
namespace Round17Small
namespace Consequences
def count : ℕ := 1048575
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
end Consequences
end Round17Small
namespace Round17
namespace Consequences
def count : ℕ := 36893488147419103231
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
end Consequences
end Round17
namespace Round18Small
namespace Consequences
def count : ℕ := 262143
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
end Consequences
end Round18Small
namespace Round18
namespace Consequences
def count : ℕ := 33554431
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
end Consequences
end Round18
namespace Round19Original
namespace Consequences
def count : ℕ := 17179869183
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
end Consequences
end Round19Original
namespace Round19
namespace Consequences
def count : ℕ := 36893488147419103231
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
end Consequences
end Round19
namespace Round20
namespace Consequences
def count : ℕ := 36893488147419103231
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
end Consequences
end Round20
namespace Round21
namespace Consequences
def count : ℕ := 249615
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
theorem timerBound (y : ℝ) (hy : y^3 = (mu:ℝ)) :
    (↑(offset+lastMass/3):ℝ) + (1947/1000:Q)*y ≤ (residual:ℝ) :=
  Schedule.timer _ (1947/1000) mu cubeHi (by decide +kernel) y hy
#print axioms timerBound
end Consequences
end Round21
namespace Round22
namespace Consequences
def count : ℕ := 249425
theorem massSum : (∑ i ∈ Finset.range count,
    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=
  Schedule.normalized (by decide +kernel)
theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel
theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=
  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)
theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=
  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)
#print axioms massSum
#print axioms bandOrder
#print axioms farRecognition
#print axioms topRecognition
theorem timerBound (y : ℝ) (hy : y^3 = (mu:ℝ)) :
    (↑(offset+lastMass/3):ℝ) + (1947/1000:Q)*y ≤ (residual:ℝ) :=
  Schedule.timer _ (1947/1000) mu cubeHi (by decide +kernel) y hy
#print axioms timerBound
end Consequences
end Round22
