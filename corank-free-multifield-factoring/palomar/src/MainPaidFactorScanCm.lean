/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapePrivateFactorScan
import all BitTapePrivateFactorScan

@[expose] public section

/-! Charge each actual Main callback on its certified work. Run the
same factor scan and keep the original unread fair suffix. -/
noncomputable section
namespace MainPaidFactorScanCm

open BitTape BitXCode BitTape.Private
open BitTape.Private.FactorScan (Fits snapshot resume one active idle lap block tick reach controller
  span bound input tree Pe beginCode guardCode selectCode resumeCode boot exit_run guard_call select_call resume_call)
open BitTape.Private.Source (outTree)
open TreeIO (width state fee)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open SmallPart (Factors value)
open BitDirectPrivateSlots (Trial primes)
open BitTape.Genus (width_num)
open BitTape.Pair (Port)

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

variable {N W fare : ℕ} {p : Pe} {fs : Factors} {rs : Records}
    {P : Draw.Block Port} {ctx : T} {src : Trial N}
    {w t : List Bool} {o : Outcome N Records}

def Served (P : Draw.Block Port) (ctx : T) (N W fare : ℕ) (src : Trial N) : Prop :=
  ∀ (prime : ℕ), prime.Prime → prime ≤ N → ∀ {bits tail : List Bool} {answer : Outcome N Word},
    src prime bits = some (answer,tail) → ∃ used, bits = used ++ tail ∧ width (outTree answer) ≤ W ∧
      P.Exec (state (.pair ctx (num prime)) true) (state (outTree answer) false) used fare

theorem one_exec (h : Fits N W (p::fs) rs) {o : Outcome N Word}
    {u : List Bool} (fit : width (outTree o) ≤ W)
    (read : P.Exec (state (.pair ctx (num p.1)) true) (state (outTree o) false) u (fare)) :
    (one P).Exec (state (snapshot ctx (p::fs) rs) true)
      (state (resume ctx p fs rs o).1 (resume ctx p fs rs o).2) u
      (5*span N W (width ctx)+fee selectCode (reach N W (width ctx))+
        fee resumeCode (reach N W (width ctx))+fare+16) := by
  have ⟨g,le⟩ := h.widths ctx
  have arg := width_num p.1
  have ll := Nat.size_le_size (h.valid p List.mem_cons_self).2.1
  have enter := Elliptic.fire (select_call ctx p fs rs)
    (show _ ≤ reach N W (width ctx) by
      rw [TreeIO.pair_width];unfold reach;simp only [span] at g ⊢;omega)
  have final : width (resume ctx p fs rs o).1 ≤ span N W (width ctx) := by
    cases o with
    | row w => exact ((h.advance fit).widths ctx).1
    | failed => exact fit.trans (by unfold span bound;omega)
    | factor => exact fit.trans (by unfold span bound;omega)
  have leave := Elliptic.fire (resume_call ctx p fs rs o)
    (show _ ≤ reach N W (width ctx) by
      rw [TreeIO.pair_width];unfold reach;simp only [span,bound] at g final ⊢;omega)
  have call := (ScreenReport.keep_exec (enter.draw.seq read)).seq leave.draw
  rw [List.nil_append,List.append_nil] at call
  exact call.mono (by unfold ScreenReport.keepCost;omega)

theorem lap_exec (h : Fits N W (p::fs) rs) {o : Outcome N Word}
    {u : List Bool} (fit : width (outTree o) ≤ W)
    (read : P.Exec (state (.pair ctx (num p.1)) true) (state (outTree o) false) u (fare)) :
    (lap P).Travel .second (state (snapshot ctx (p::fs) rs) true)
      (state (resume ctx p fs rs o).1 (resume ctx p fs rs o).2) u
      (tick N W (width ctx)+fare) := by
  have g := (h.widths ctx).1
  have ok := Elliptic.fire (guard_call ctx p fs rs)
    (show _ ≤ reach N W (width ctx) by unfold reach;omega)
  have test : active (peek (state (snapshot ctx (p::fs) rs) true))=true := rfl
  have run := ok.draw.seq (Draw.Block.choose_yes (D:=idle) test (one_exec h fit read))
  rw [List.nil_append] at run
  exact (Draw.Block.Exec.travel (i:=Port.second) run (by nofun)).mono (by unfold tick;omega)

open BitTape.Private.FactorScan (completed completed_step first poly exponent)

def work (N W h fare n : ℕ) := (n+1)*tick N W h+n*fare
theorem work_step (N W h fare n : ℕ) :
    tick N W h+fare+work N W h fare n=work N W h fare (n+1) := by
  simp only [work,Nat.succ_mul]
  omega

theorem travel (serve : Served P ctx N W fare src) (fits : Fits N W fs rs)
    (hit : primes src fs w=some (o,t)) :
    ∃ u, w=u++t ∧ width (tree (completed rs o)) ≤ bound N W ∧
      (lap P).Travel .second (state (snapshot ctx fs rs) true) (state (tree (completed rs o)) false)
        u (work N W (width ctx) fare fs.length) := by
  induction fs generalizing w o rs with
  | nil =>
    rw [primes] at hit
    cases hit
    simp only [completed,List.append_nil]
    exact ⟨[],rfl,fits.done,(exit_run P ctx fits).mono (by simp [work])⟩
  | cons p fs ih =>
    rw [primes] at hit
    rcases e : src p.1 w with _|⟨v,tail⟩
    · rw [e] at hit;cases hit
    obtain ⟨prime,small,_⟩ := fits.valid p List.mem_cons_self
    obtain ⟨u,start,sz,run⟩ := serve p.1 prime small e
    have turn := lap_exec fits sz run
    rw [List.length_cons,←work_step]
    rw [e,Option.bind_some] at hit
    cases v with
    | failed =>
      cases hit
      exact ⟨u,start,sz.trans (by unfold bound;omega),turn.mono (Nat.le_add_right _ _)⟩
    | factor d ok =>
      cases hit
      exact ⟨u,start,sz.trans (by unfold bound;omega),turn.mono (Nat.le_add_right _ _)⟩
    | row x =>
      obtain ⟨⟨q,s⟩,reply,eq⟩ := Option.map_eq_some_iff.mp hit
      change (PrivateFactorSearchLoop.consReturned p x q,s)=(o,t) at eq
      cases eq
      rw [completed_step]
      obtain ⟨a,finish,le,go⟩ := ih (w:=tail) (fits.advance sz) reply
      exact ⟨u++a,by rw [start,finish,List.append_assoc],le,turn.trans go⟩

def price (N W h fare n : ℕ) := (N.size+W+h+2)^exponent+n*fare

theorem exec (serve : Served P ctx N W fare src)
    (legal : ∀ pe∈fs,pe.1.Prime ∧ 0<pe.2) (prod : value fs ≤ N)
    (hit : primes src fs w=some (o,t)) :
    ∃ u, w=u++t ∧ width (tree o) ≤ bound N W ∧
      (block P).Exec (state (input ctx fs) true) (state (tree o) false)
        u (price N W (width ctx) fare fs.length) := by
  have fit := first legal prod W
  obtain ⟨u,e,sz,run⟩ := travel serve fit hit
  have eq : completed [] o=o := by cases o <;> rfl
  rw [eq] at sz run
  have exec := (boot fit ctx).draw.seq (run.exit rfl)
  rw [List.nil_append] at exec
  have ctl : controller N W (width ctx) ≤ (N.size+W+width ctx+2)^exponent :=
    poly.choose_spec ⟨N,W,width ctx⟩
  have count : fs.length ≤ N.size := fit.size
  have inc := Nat.mul_le_mul_right (tick N W (width ctx)) (Nat.add_le_add_right count 1)
  exact ⟨u,e,sz,exec.mono (by unfold work price;unfold controller at ctl;omega)⟩
end MainPaidFactorScanCm

#print axioms MainPaidFactorScanCm.lap_exec
#print axioms MainPaidFactorScanCm.travel
#print axioms MainPaidFactorScanCm.exec
