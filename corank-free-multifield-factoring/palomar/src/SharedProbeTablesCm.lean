module

public import FreshProbeTapeCm
public import BitYSetupTables
public import BitYSetupCalls
import all BitYSetupTables
import all BitYSetupCalls

public section

/-! Install Brown's probe lookup closures from a common-degree
serialized field bank with an arbitrary auxiliary field count. -/
noncomputable section
namespace SharedProbeTablesCm
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000

open BitTape BitXCode BitYCost BitYFamily BitYSetup
open RoughInitializedSetupPacket (Accepted)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open LateUniformProbeFamily (width)
open BitYProbeCount (Tables)
open BitYProbeCount (access)

@[expose] def field {n m : ℕ} (records : Accepted n × List (Accepted n))
    (length : records.2.length = m) : FieldSlot m → Accepted n
  | none => records.1
  | some i => records.2[i.val]'(length.symm ▸ i.isLt)

@[expose] def forms {n m : ℕ} (records : Accepted n × List (Accepted n)) (length : records.2.length = m)
    (slot : FieldSlot m) := (field records length slot).field

@[expose] def degrees (N n : ℕ) (r : T) := T.pair BitYSetup.degree (σ N n n r)
@[expose] def proposals (N n : ℕ) (r : T) := T.pair absent (σ N n n r)
@[expose] def coeffs (N n : ℕ) (r : T) := T.pair form (σ N n n r)
@[expose] def sizes (N n : ℕ) (r : T) := T.pair metadata (σ N n n r)

@[expose] def visit (N n m B K : ℕ) :=
  access m + (N.size + 2) ^ BitYSeed.exp widthFast +
    (N.size + n + (width N).size + B + K + 2) ^ BitYMetadata.exponent + 150

private theorem degree_run (N n m : ℕ) (r z : T) (i : FieldSlot m) :
    Within BitYSetup.degree (.pair (slot i) (.pair z (σ N n n r))) (num n) 10 := by
  cases i with
  | none => exact (Within.no Within.arg Within.outer.right.left).mono (by decide)
  | some j => exact (Within.yes Within.arg Within.outer.right.right.left).mono (by decide)

theorem install_tables {N n m B K : ℕ} {records : Accepted n × List (Accepted n)} {r : T}
    (length : records.2.length = m) (data : PricedRows n n K records r)
    (bound : ∀ i j, (forms records length i j).natAbs.size ≤ B) :
    Tables (n := fun _ : FieldSlot m => n) (forms records length)
      (fun i => BitIntegerProbeCursor.numbers N n (forms records length i) (width N))
      (degrees N n r) (proposals N n r) (coeffs N n r) (sizes N n r) (visit N n m B K) K := by
  obtain ⟨u,w,rfl,main,aux⟩ := data
  have table (i : FieldSlot m) :
      ∃ v, (∀ z, Within form (.pair (slot i) (.pair z (σ N n n (.pair u w)))) v (access m + 40)) ∧
      ∀ j, Call v (num j.val) (integer (forms records length i j)) K := by
    cases i with
    | none =>
      refine ⟨_, ?_, main⟩
      intro z
      exact ((Within.no Within.arg Within.outer.right.right.right.left).snd.snd.snd.fst).mono
        (by omega)
    | some i =>
      have ht : i.val < records.2.length := length.symm ▸ i.isLt
      obtain ⟨x,e,hx⟩ := nth aux i.val ht
      refine ⟨_, ?_, hx⟩
      intro z
      have mon : access i.val ≤ access m := by
        unfold access
        exact Nat.mul_le_mul i.isLt.le (by have := Nat.size_le_size i.isLt.le; omega)
      exact ((Within.yes Within.arg (Within.app .lam
        (Within.arg.left.mk Within.outer.right.right.right.right) (e _))).snd.snd.snd.fst).mono (by omega)
  intro i
  obtain ⟨v, fetched, charged⟩ := table i
  let ctx := T.pair (slot i) (.pair metadata (σ N n n (.pair u w)))
  have nRead : Within (.fst .outer) ctx (num N) 4 := Within.outer.left
  have y := BitYMetadata.counted nRead (degree_run N n m (.pair u w) metadata i)
    (fetched metadata) (BitYSeed.unary_count widthFast nRead) charged (bound i)
  refine ⟨.nil, v, _, Call.body ((degree_run N n m (.pair u w) BitYSetup.degree i).mono ?_),
    Call.body (Within.literal.mono ?_), Call.body ((fetched form).mono ?_),
    Call.body (y.mono ?_), ?_, charged⟩
  · unfold visit; omega
  · unfold visit; omega
  · unfold visit; omega
  · unfold visit; omega
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

@[expose] def input (N n m A : ℕ) (fields : T) :=
  T.pair (num N) (.pair (num n) (.pair (num m) (.pair (num A) fields)))

private def close : T :=
  let old := T.outer.fst
  let d := T.mk (.literal BitYSetup.degree) .arg
  let p := T.mk (.literal absent) .arg
  let f := T.mk (.literal form) .arg
  let y := T.mk (.literal metadata) .arg
  let job := T.mk T.arg.fst (.mk old.snd.snd.fst
    (.mk d (.mk p (.mk f (.mk y old.snd.snd.snd.fst)))))
  .mk job (.literal (.bit true))

private def outer : T :=
  let d := T.arg.snd.fst
  let rowBank := T.arg.snd.snd.snd.snd
  .app (.lam close) (.mk T.arg.fst (.mk d (.mk d rowBank)))

def program : T := .pair outer .nil

theorem install_call (N n m A : ℕ) (fields : T) :
    Call program (input N n m A fields)
      (.pair (FreshProbeTapeCm.header N m A (degrees N n fields) (proposals N n fields)
        (coeffs N n fields) (sizes N n fields)) (.bit true)) 100 := by
  apply Call.body
  let ρ := TreeIO.frame outer (input N n m A fields) .nil
  let inner := TreeIO.frame close (σ N n n fields) ρ
  have a : Within .arg ρ (input N n m A fields) 2 := Within.arg
  have h := a.left.mk (a.right.left.mk (a.right.left.mk a.right.right.right.right))
  have captured : Within .arg inner (σ N n n fields) 2 := Within.arg
  have old : Within T.outer.fst inner (input N n m A fields) 4 := Within.outer.left
  have exported := captured.left.mk (old.right.right.left.mk
    ((Within.literal (y := BitYSetup.degree) |>.mk captured).mk
      ((Within.literal (y := absent) |>.mk captured).mk
        ((Within.literal (y := form) |>.mk captured).mk
          ((Within.literal (y := metadata) |>.mk captured).mk old.right.right.right.left)))))
  exact (Within.app Within.lam h (exported.mk Within.literal)).mono (by decide)

def install := TreeIO.body program

theorem install_exec (N n m A : ℕ) (fields : T) :
    let result := FreshProbeTapeCm.header N m A (degrees N n fields) (proposals N n fields)
      (coeffs N n fields) (sizes N n fields)
    install.Exec (TreeIO.state (input N n m A fields) true) (TreeIO.state result true)
      (TreeIO.bill program (input N n m A fields) result true 100) :=
  TreeIO.one (install_call N n m A fields)

end SharedProbeTablesCm

#print axioms SharedProbeTablesCm.install_tables
#print axioms SharedProbeTablesCm.install_exec
