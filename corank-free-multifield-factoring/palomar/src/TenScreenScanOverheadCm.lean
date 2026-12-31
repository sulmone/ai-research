/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenGatePriceCm
public import TenScreenNumericPriceCm
public import BitTapePrivateScreens
import all BitTapePrivateScreens
import all ConfigurablePrivateScreensCm

@[expose] public section

/-! Polynomial work for the tape operations surrounding an actual
ten-window report, including the saved packet and the checked reply. -/
noncomputable section
namespace TenScreenScanOverheadCm

open BitTape
open BitXCode (T num smallTree)
open BitYFeasible (Small)
open TreeIO (width)
open MainPrivateScreenReports (State)
open ConfigurablePrivateScreensCm (Window advance finishPrice packet visitPrice windowsTree)
open TenScreenNumericCm (window)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000

private theorem windows_le {xs ys : List Window} (rel : xs.Sublist ys) :
    width (windowsTree xs) ≤ width (windowsTree ys) := by
  induction rel with
  | slnil => exact le_rfl
  | cons j _ ih =>
    change _ ≤ width (.pair j.tree (windowsTree _))
    rw [TreeIO.pair_width]
    omega
  | cons_cons j _ ih =>
    change width (.pair j.tree (windowsTree _)) ≤ width (.pair j.tree (windowsTree _))
    simp only [TreeIO.pair_width]
    omega

private def vol (n : ℕ) := 5*n + 3
private def readsBound (n : ℕ) := vol n * BitYPrivate.extractUnit n
private def roomBound (n : ℕ) := 64 * (n+1) * vol n + readsBound n

private theorem reads_le {r N : ℕ} (fit : r ≤ N) : ScreenReport.reads r ≤ readsBound N.size := by
  have sizes := Nat.size_le_size fit
  have potential := BitYPre.potential_size r
  have volFit : ScreenReport.volume r ≤ vol N.size := by
    unfold ScreenReport.volume vol
    omega
  unfold ScreenReport.reads readsBound BitYPrivate.extractUnit BitYArithmetic.powStepCost
  gcongr

private theorem room_le {r N : ℕ} (fit : r ≤ N) : ScreenReport.treeRoom r ≤ roomBound N.size := by
  have sizes := Nat.size_le_size fit
  have potential := BitYPre.potential_size r
  have volFit : ScreenReport.volume r ≤ vol N.size := by
    unfold ScreenReport.volume vol
    omega
  unfold ScreenReport.treeRoom roomBound
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right sizes 1)) volFit) (reads_le fit)

private theorem reads_small : Small Nat.size (fun N => readsBound N.size) := by
  let S := Small.scale (w := Nat.size)
  let C := Small.const (w := Nat.size)
  have volSmall := ((C 5).mul S).add (C 3)
  have step := (((C 2).mul ((S.add (C 1)).mul
    (((C 64).mul (S.add (C 1))).add (C 60)))).add (C 77))
  have term := S.mul (((C 64).mul S).add (C 60))
  exact volSmall.mul (((((S.mul step).add (S.mul (term.add (C 46)))).add term).add ((C 82).mul S)).add (C 220))

private theorem room_small : Small Nat.size (fun N => roomBound N.size) :=
  (((Small.const 64).mul (Small.scale.add (Small.const 1))).mul
    (((Small.const 5).mul Small.scale).add (Small.const 3))).add reads_small

private theorem commit_small : Small Nat.size (fun N =>
    readsBound N.size + N.size * PrivateWindowCountCm.stepFee N.size + 160 * N.size + 450) := by
  let S := Small.scale (w := Nat.size)
  let C := Small.const (w := Nat.size)
  have step := ((S.mul (((C 76).mul S).add (C 150))).add ((C 167).mul S)).add (C 450)
  exact (((reads_small.add (S.mul step)).add ((C 160).mul S)).add (C 450))

theorem state_small {V : Type} (N : V → ℕ) {a : V → ℕ} (s : (v : V) → State (a v))
    (fit : ∀ v, a v ≤ N v) : Small (fun v => (N v).size) (fun v => width (BitYScreen.stateTree (s v))) := by
  let S := Small.scale (w := Nat.size)
  let C := Small.const (w := Nat.size)
  have h : Small Nat.size BitTape.Private.Screens.shape :=
    ((((((C 8).mul S).add (C 4)).mul S).add ((C 4).mul S)).add (C 40))
  exact (h.pull N).mono fun v => BitTape.Private.Screens.state_width (s v) (fit v)

theorem packet_small {V : Type} (N : V → ℕ) {a : V → ℕ} (s : (v : V) → State (a v))
    (fit : ∀ v, a v ≤ N v) (windows : V → List Window)
    (mounted : ∀ v, (windows v).Sublist (List.ofFn (window (N v)))) :
    Small (fun v => (N v).size) (fun v => width (packet (N v) (s v) (windows v))) := by
  let S := Small.scale (w := Nat.size)
  let C := Small.const (w := Nat.size)
  have modulus := (((C 4).mul S).add (C 1)).mono (fun n => Genus.width_num n)
  have list := (TenScreenNumericPriceCm.schedule_width.pull N).mono
    (fun v => windows_le (mounted v))
  apply (((modulus.pull N).add (state_small N s fit)).add list).add (Small.const 2) |>.mono
  intro v
  unfold packet
  simp only [TreeIO.pair_width]
  omega

private structure Visit where
  N : ℕ
  pos : 0 < N
  a : ℕ
  fit : a ≤ N
  s : State a
  i : Fin 10
  tail : List Window
  mounted : ((window N i) :: tail).Sublist (List.ofFn (window N))
  report : SmallPart.Tree s.remaining
  shape : ScreenReport.shape report

private def Visit.next (v : Visit) : State v.a := advance v.s (window v.N v.i).target v.report
private def Visit.ok (v : Visit) : Bool := (window v.N v.i).passed v.next
private def Visit.out (v : Visit) : T := if v.ok then packet v.N v.next v.tail else .nil

private theorem visits_small : Small (fun v : Visit => v.N.size) (fun v =>
    visitPrice v.N v.s (window v.N v.i) v.tail v.report + 2 -
      ConfigurablePrivateScreensCm.reportPrice v.N v.s.remaining (window v.N v.i)) := by
  have old := packet_small Visit.N Visit.s Visit.fit (fun v => window v.N v.i :: v.tail) Visit.mounted
  have after := packet_small Visit.N Visit.next Visit.fit Visit.tail
    (fun v => (List.sublist_cons_self (a := window v.N v.i) v.tail).trans v.mounted)
  have output : Small (fun v : Visit => v.N.size) (fun v => width v.out) :=
    (after.add (Small.const 1)).mono fun v => by
      unfold Visit.out
      cases v.ok <;> simp only [Bool.false_eq_true, ite_false, ite_true, TreeIO.nil_width] <;> omega
  have request : Small (fun v : Visit => v.N.size) (fun v =>
      width (ScreenReport.request true ((window v.N v.i).job v.N v.s.remaining))) := by
    apply ((((Small.const 6).mul Small.scale).add (Small.const 3)).mul (Small.const 80)).mono
    intro v
    apply (ScreenReport.req_width _ _).trans
    have target : (window v.N v.i).target.size ≤ v.N.size + 1 := by
      change ((2 : ℕ) ^ TenScreenNumericCm.bitCut v.N v.i).size ≤ _
      rw [Nat.size_pow]
      have fit := TenScreenGatePriceCm.bitCut_le_size v.pos v.i
      omega
    have base := (Nat.size_le_size (TenScreenNumericCm.base_le_target v.N v.i)).trans target
    have r := Nat.size_le_size ((BitYScreen.limits v.s).2.2.trans v.fit)
    unfold ScreenReport.dataRoom ScreenReport.size Window.job
    dsimp only
    omega
  have reply : Small (fun v : Visit => v.N.size) (fun v => width (smallTree v.report)) :=
    (room_small.pull Visit.N).mono fun v => (ScreenReport.width_reached v.shape).trans
      (room_le ((BitYScreen.limits v.s).2.2.trans v.fit))
  have prep : Small (fun v : Visit => v.N.size) (fun v => 76 * v.N.size + 200) :=
    ((Small.const 76).mul Small.scale).add (Small.const 200)
  have commit : Small (fun v : Visit => v.N.size) (fun v => ScreenReport.reads v.s.remaining +
      v.N.size * PrivateWindowCountCm.stepFee v.N.size + 160 * v.N.size + 450) :=
    (commit_small.pull Visit.N).mono fun v => by
      have r := reads_le ((BitYScreen.limits v.s).2.2.trans v.fit)
      omega
  apply ((Suspend.overhead_small (a := fun _ => true) (b := Visit.ok)
    ConfigurablePrivateScreensCm.prepareCode ConfigurablePrivateScreensCm.commitCode
    old request reply output prep commit).add (Small.const 1)).mono
  intro v
  let x := packet v.N v.s (window v.N v.i :: v.tail)
  let p := Suspend.prepFee ConfigurablePrivateScreensCm.prepareCode x
    (ScreenReport.request true ((window v.N v.i).job v.N v.s.remaining)) true (76 * v.N.size + 200)
  let q := Suspend.commitPrice ConfigurablePrivateScreensCm.commitCode x (smallTree v.report) v.out v.ok
    (ScreenReport.reads v.s.remaining + v.N.size * PrivateWindowCountCm.stepFee v.N.size + 160 * v.N.size + 450)
  let gate := ConfigurablePrivateScreensCm.reportPrice v.N v.s.remaining (window v.N v.i)
  change p + q + gate + 6 + 2 - gate ≤ p + q + 7 + 1
  omega

theorem visit_overhead : ∃ d : ℕ,
    ∀ {N a : ℕ} (_pos : 0 < N) (_fit : a ≤ N) (s : State a) (i : Fin 10)
      (tail : List Window) (_mounted : (window N i :: tail).Sublist (List.ofFn (window N)))
      (report : SmallPart.Tree s.remaining) (_shape : ScreenReport.shape report),
      visitPrice N s (window N i) tail report + 2 ≤
        ConfigurablePrivateScreensCm.reportPrice N s.remaining (window N i) + (N.size + 2)^d := by
  obtain ⟨d, bound⟩ := visits_small
  refine ⟨d, ?_⟩
  intro N a pos fit s i tail mounted report shape
  have h := bound ⟨N, pos, a, fit, s, i, tail, mounted, report, shape⟩
  change visitPrice N s (window N i) tail report + 2 -
    ConfigurablePrivateScreensCm.reportPrice N s.remaining (window N i) ≤ (N.size + 2)^d at h
  omega

end TenScreenScanOverheadCm

#print axioms TenScreenScanOverheadCm.visit_overhead
