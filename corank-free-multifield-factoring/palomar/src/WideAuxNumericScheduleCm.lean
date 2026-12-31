module

public import RetimedWideGeometryCm
public import WideRelaxedAuxSourceCm

@[expose] public section

/-! Rational selectors for the retimed wide source and its twenty-five
internal frames. The common algebraic floor and independent rational
cutoff are passed to the existing physical dispatcher. -/
noncomputable section
namespace WideAuxNumericScheduleCm

open BitAuxiliaryNumberSchedule (Frame Schedule alphabet)
open BitSeedSelection.IntegerSchedule (mainDegree)
open BitTape.Public (Field)
open RelaxedDispatchCm (Mount)

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

structure Rates where
  base : ℚ
  reserve : ℚ
  rational : ℚ

namespace Rates

variable (r : Rates)

def degree := 3 * r.base / 2
def loss := 1 / (3 * r.degree * r.rational)
def denominator := 3 * (r.base - r.loss - r.reserve)
def width (P : ℚ) := (P + r.base + r.reserve) / 2
def rawChild (P : ℚ) := (1 / r.degree + r.degree * r.width P) / r.denominator
def child (P : ℚ) := max r.base (r.rawChild P)
def sourceChild := (1 / r.degree + r.degree * (1024 + r.base + r.reserve) / 2) / (r.denominator - r.degree / 2)
def sourceWidth := (1024 + r.sourceChild + r.base + r.reserve) / 2

def iter : ℕ → ℚ
  | 0 => max r.base r.sourceChild
  | n+1 => r.child (iter n)

private theorem max_cast (a b : ℚ) : ((max a b : ℚ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,max_eq_right (by exact_mod_cast h : (a : ℝ) ≤ (b : ℝ))]
  · rw [max_eq_left h,max_eq_left (by exact_mod_cast h : (b : ℝ) ≤ (a : ℝ))]

theorem degree_real : (r.degree : ℝ) = RetimedWideGeometryCm.degreeRate r.base := by
  norm_num [degree,RetimedWideGeometryCm.degreeRate,Rat.cast_mul,Rat.cast_div]

theorem loss_real (rad : (r.rational : ℝ) = RetimedWideGeometryCm.rationalCap) :
    (r.loss : ℝ) = RetimedWideGeometryCm.rationalLoss r.base := by
  norm_num [loss,RetimedWideGeometryCm.rationalLoss,Rat.cast_div,Rat.cast_mul,degree_real,rad]

theorem denominator_real (rad : (r.rational : ℝ) = RetimedWideGeometryCm.rationalCap) :
    (r.denominator : ℝ) = RetimedWideGeometryCm.denominator r.base r.reserve := by
  norm_num [denominator,RetimedWideGeometryCm.denominator,Rat.cast_mul,Rat.cast_sub,loss_real,rad]

theorem width_real (P : ℚ) : (r.width P : ℝ) = RetimedWideGeometryCm.innerWidth r.base r.reserve P := by
  norm_num [width,RetimedWideGeometryCm.innerWidth,Rat.cast_add,Rat.cast_div]

theorem rawChild_real (rad : (r.rational : ℝ) = RetimedWideGeometryCm.rationalCap) (P : ℚ) :
    (r.rawChild P : ℝ) = RetimedWideGeometryCm.rawChild r.base r.reserve P := by
  norm_num [rawChild,RetimedWideGeometryCm.rawChild,Rat.cast_div,Rat.cast_add,Rat.cast_mul,
    degree_real,width_real,denominator_real,rad]

theorem child_real (rad : (r.rational : ℝ) = RetimedWideGeometryCm.rationalCap) (P : ℚ) :
    (r.child P : ℝ) = RetimedWideGeometryCm.child r.base r.reserve P := by
  rw [child,max_cast,rawChild_real _ rad,RetimedWideGeometryCm.child]

theorem sourceChild_real (rad : (r.rational : ℝ) = RetimedWideGeometryCm.rationalCap) :
    (r.sourceChild : ℝ) = RetimedWideGeometryCm.sourceChild r.base r.reserve := by
  norm_num [sourceChild,RetimedWideGeometryCm.sourceChild,RetimedWideGeometryCm.sourceCap,
    Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,degree_real,denominator_real,rad]

theorem sourceWidth_real (rad : (r.rational : ℝ) = RetimedWideGeometryCm.rationalCap) :
    (r.sourceWidth : ℝ) = RetimedWideGeometryCm.sourceWidth r.base r.reserve := by
  norm_num [sourceWidth,RetimedWideGeometryCm.sourceWidth,RetimedWideGeometryCm.sourceCap,
    Rat.cast_div,Rat.cast_add,sourceChild_real,rad]

theorem iter_real (rad : (r.rational : ℝ) = RetimedWideGeometryCm.rationalCap) (n : ℕ) :
    (r.iter n : ℝ) = RetimedWideGeometryCm.iter r.base r.reserve n
      (max (r.base : ℝ) (RetimedWideGeometryCm.sourceChild r.base r.reserve)) := by
  induction n with
  | zero => rw [iter,max_cast,sourceChild_real _ rad,RetimedWideGeometryCm.iter]
  | succ n ih => rw [iter,child_real _ rad,ih,RetimedWideGeometryCm.iter]

theorem terminal (rad : (r.rational : ℝ) = RetimedWideGeometryCm.rationalCap)
    (below : (95/100 : ℝ) ≤ r.base) (above : (r.base : ℝ) ≤ 24/25)
    (nonnegative : 0 ≤ (r.reserve : ℝ)) (small : (r.reserve : ℝ) ≤ 1/10000) :
    r.iter 25 = r.base := by
  exact_mod_cast (r.iter_real rad 25).trans (RetimedWideGeometryCm.terminal below above nonnegative small)

end Rates

variable {N : ℕ}

def algebraicBase (r : Rates) (N : ℕ) := LatePrivateCutoffs.units r.base N

def auxiliary (r : Rates) (N d : ℕ) (x : ℚ) := alphabet N d r.degree x

def rationalCutoff (r : Rates) (N d : ℕ) := auxiliary r N d r.rational

def threshold (r : Rates) (N d : ℕ) (x : ℚ) :=
  if x = r.base then algebraicBase r N else auxiliary r N d x

def first (r : Rates) (N d : ℕ) : Frame :=
  ⟨auxiliary r N d r.sourceWidth, alphabet N (mainDegree N) (83/100) 1024,
    threshold r N d (r.iter 0)⟩

def frame (r : Rates) (N d i : ℕ) : Frame :=
  ⟨auxiliary r N d (r.width (r.iter i)), threshold r N d (r.iter i), threshold r N d (r.iter (i+1))⟩

def schedule (r : Rates) (N d height : ℕ) : Schedule :=
  ⟨height,algebraicBase r N,algebraicBase r N,first r N d,List.ofFn (fun i : Fin 25 => frame r N d i)⟩

def mount (r : Rates) (resident : Field N) : Mount N :=
  ⟨{resident with S := schedule r N resident.d resident.S.height},rationalCutoff r N resident.d⟩

theorem original_field (r : Rates) (resident : Field N) :
    (mount r resident).field.F = resident.F ∧ (mount r resident).field.Q = resident.Q ∧
      (mount r resident).field.r = resident.r ∧ (mount r resident).field.bad = resident.bad :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem linked (r : Rates) (N d i : ℕ) :
    (first r N d).child = (frame r N d 0).parent ∧ (frame r N d i).child = (frame r N d (i+1)).parent :=
  ⟨rfl,rfl⟩

theorem last_child (r : Rates) (N d : ℕ) (rad : (r.rational : ℝ) = RetimedWideGeometryCm.rationalCap)
    (below : (95/100 : ℝ) ≤ r.base) (above : (r.base : ℝ) ≤ 24/25)
    (nonnegative : 0 ≤ (r.reserve : ℝ)) (small : (r.reserve : ℝ) ≤ 1/10000) :
    (frame r N d 24).child = algebraicBase r N := by
  change threshold r N d (r.iter 25) = algebraicBase r N
  simp [threshold,r.terminal rad below above nonnegative small]

theorem depth (r : Rates) (resident : Field N) : RelaxedDescentCm.depth (mount r resident) = 26 := by
  simp [RelaxedDescentCm.depth,mount,Mount.field,schedule]

end WideAuxNumericScheduleCm

#print axioms WideAuxNumericScheduleCm.last_child
#print axioms WideAuxNumericScheduleCm.depth
