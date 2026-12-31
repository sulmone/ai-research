module

public import MainSettledFieldCm
public import RetimedMainWidthCm

public section

/-! One accessor for the Main slot specializes the original basis
closure at the reached Q,r and rebuilds the field guard from the
actual stored coefficient tape. -/
noncomputable section
namespace MainSettledSettingCm

open BitTape BitXCode BitYCost
open BitTape.Private.Entry (Setting)
open BitYSetup.Field (Strong baseForm formBits base_bound)
open BitYSetup.Field.Guard (Input)
open RoughInitializedSetupPacket (Accepted)
open BitYNumber (topCode scheduleCode topTree schedTree openFee)
open LateUniformProbeFamily (width)
open NativeInitializedField (Proposal)
open BitYFamily (widthFast)
open NativeMixedLedger (FieldSlot)

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 3200000

@[expose] def options (k : ℕ) (numeric : T) := T.pair (num k) numeric

@[expose] def carry (data numeric probes : T) : T :=
  .pair (.pair .nil (.pair .nil .nil)) (.pair data (.pair numeric probes))

@[expose] def accessor : T := .pair T.arg.snd.fst .nil

@[expose] def coordinates : T :=
  .pair (T.arg.snd.fst.snd.fst.mk T.arg.snd.fst.snd.snd.fst) .nil

@[expose] def readerInput (N n k : ℕ) (seed selected probes numeric : T) : T :=
  MainSettledFieldCm.packet N n (options k numeric) seed selected probes

variable {N n k A D K B : ℕ} {leaf : Accepted n} {selected seed base middle : T}

@[expose] def source (N : ℕ) (leaf : Accepted n) (base : T) (K B : ℕ)
    (read : ∀ i, Call base (num i.val) (integer (baseForm N n leaf.Q leaf.r i)) K)
    (bounded : ∀ i, (BitYSetup.Field.Guard.read leaf.coefficients i).natAbs.size ≤ B) : Input :=
  ⟨1,n,leaf.Q,leaf.r,baseForm N n leaf.Q leaf.r,base,leaf.coefficients,K,max B (formBits N n leaf.Q leaf.r),
    by decide, read, (fun i => (base_bound N n leaf.Q leaf.r i).trans (le_max_right _ _)),
    (fun i => (bounded i).trans (le_max_left _ _))⟩

@[expose] def discriminant (N : ℕ) (leaf : Accepted n) :=
  (BitIntegerProbeCursor.numbers N n leaf.field (width N)).bad

@[expose] def setting (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (s : Input)
    (bad : ℤ) (numeric probes : T) : Setting k N :=
  let a : Setting k N := ⟨rh, grh, s, bad, .nil⟩
  {a with key := carry a.data numeric probes}

theorem access (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (s : Input) (bad : ℤ)
    (numeric probes : T) :
    let a : Setting k N := setting rh grh s bad numeric probes
    Call accessor a.key a.data 4 :=
  Call.body (Within.arg.right.left.mono (by decide))

theorem marked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (s : Input) (bad : ℤ)
    (numeric probes : T) :
    (setting (k:=k) (N:=N) rh grh s bad numeric probes).Marked :=
  ⟨.nil, .nil, .nil, _, rfl⟩

theorem coordinate_call (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (s : Input) (bad : ℤ)
    (numeric probes : T) :
    let a : Setting k N := setting rh grh s bad numeric probes
    Call coordinates a.key (.pair (num s.Q) (num s.r)) 20 :=
  Call.body ((Within.arg.right.left.right.left.mk Within.arg.right.left.snd.snd.fst).mono (by decide))

private def body : T :=
  let source := T.arg.snd
  let K := T.arg.fst.fst
  let N := source.fst
  let n := source.snd.fst
  let seed := source.snd.snd.fst
  let row := source.snd.snd.snd.fst
  let q := row.fst
  let r := row.snd.fst
  let base := T.app (.app seed q) r
  let form := row.snd.snd.snd.fst
  let xs := row.snd.snd.fst
  let w := T.app (BitYSeed.unary widthFast) N
  let info := T.app (.app (.app (.app BitYMetadata.code N) n) form) w
  let coefficients := (T.literal (num 1)).mk (n.mk (q.mk (r.mk (base.mk xs))))
  let roots := T.app (.app topCode K) N
  let levels := T.app (.app scheduleCode K) N
  let data := N.mk (q.mk (r.mk (n.mk (info.fst.mk (coefficients.mk (roots.mk levels))))))
  let key := (T.literal (.pair .nil (.pair .nil .nil))).mk
    (data.mk (T.arg.fst.snd.mk source.snd.snd.snd.snd))
  key.mk (.literal (.bit true))

def program : T := .pair body .nil
def block := TreeIO.body program

@[expose] def fee (N n k A D K B : ℕ) :=
  A + D + (N.size+2)^BitYSeed.exp widthFast +
    (N.size+n+(width N).size+B+K+2)^BitYMetadata.exponent + openFee k N + 235

theorem counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (numeric probes : T) (exactRow : Strong n leaf selected)
    (head : Call seed (num leaf.Q) middle A) (offset : Call middle (num leaf.r) base D)
    (read : ∀ i, Call base (num i.val) (integer (baseForm N n leaf.Q leaf.r i)) K)
    (bounds : ∀ i, (BitYSetup.Field.Guard.read leaf.coefficients i).natAbs.size ≤ B)
    (fieldBound : ∀ i, (leaf.field i).natAbs.size ≤ B)
    (fieldPrice : BitYProbeCount.access (n+3)+20 ≤ K) :
    let a : Setting k N := setting rh grh (source N leaf base K B read bounds)
      (discriminant N leaf) numeric probes
    Call program (readerInput N n k seed selected probes numeric) (.pair a.key (.bit true))
      (fee N n k A D K B) := by
  intro a
  apply Call.body
  let ρ := BitTape.TreeIO.frame body (readerInput N n k seed selected probes numeric) .nil
  have original : Within .arg ρ (readerInput N n k seed selected probes numeric) 2 := .arg
  have data := original.right
  have numN := data.left
  have degreeInput := data.right.left
  have seed := data.right.right.left
  have t := data.right.snd.snd.fst
  have q := t.fst
  change Within _ ρ selected.left _ at q
  rw [show selected.left=num leaf.Q from exactRow.1.1] at q
  have r := t.snd.fst
  change Within _ ρ selected.right.left _ at r
  rw [show selected.right.left=num leaf.r from exactRow.1.2.1] at r
  have coeff := offset.run (head.run seed q) r
  have w := BitYSeed.unary_count widthFast numN
  have numbers := BitYMetadata.counted numN degreeInput t.snd.snd.snd.fst w
    (fun i => (exactRow.2 i).mono fieldPrice) fieldBound
  have xs := t.snd.snd.fst
  change Within _ ρ selected.right.right.left _ at xs
  rw [BitYSetup.Field.Guard.tree_exact exactRow.1.2.2.1] at xs
  have guard := (Within.literal (y:=num 1)).mk (degreeInput.mk (q.mk (r.mk (coeff.mk xs))))
  have keyIndex := original.left.left
  have top := Within.app (Within.app Within.lam keyIndex Within.lam) numN (BitYNumber.top_body k N ρ)
  have future := Within.app (Within.app Within.lam keyIndex Within.lam) numN (BitYNumber.schedule_body k N ρ)
  have assembled := numN.mk (q.mk (r.mk (degreeInput.mk (numbers.left.mk (guard.mk (top.mk future))))))
  have full := (Within.literal (y:=T.pair .nil (.pair .nil .nil))).mk
    (assembled.mk (original.left.right.mk data.right.right.right.right))
  exact (full.mk (Within.literal (y:=T.bit true))).mono (by unfold fee; omega)

/-- The same reached pool row supplies the actual Main tape form. -/
theorem reached_form [NeZero N] {Q r slots : ℕ} {bits tail : List Bool}
    {outs : List (MainInternalChildLoop.Outcome N (Accepted n))}
    (pool : SharedRootDrawCm.poolRun (baseForm N n) Q r slots bits = some (outs, tail))
    (present : leaf ∈ AcceptedFieldArchiveCm.accepted outs.reverse)
    (read : ∀ i, Call base (num i.val) (integer (baseForm N n leaf.Q leaf.r i)) K)
    (bounds : ∀ i, (BitYSetup.Field.Guard.read leaf.coefficients i).natAbs.size ≤ B) :
    BitYSetup.Field.Guard.F (source N leaf base K B read bounds) = leaf.field := by
  obtain ⟨o, inArchive, only⟩ := List.mem_filterMap.mp present
  have mem : MainInternalChildLoop.Outcome.row leaf ∈ outs := by
    cases o with
    | failed => cases only
    | factor d proper => cases only
    | row v =>
      have same : v = leaf := Option.some.inj only
      subst v
      exact List.mem_reverse.mp inArchive
  obtain ⟨q, r', good⟩ := SharedRootDrawCm.pool_rows pool leaf mem
  change MainParentChildIncidences.tapeForm leaf.Q leaf.r
    (baseForm N n leaf.Q leaf.r) leaf.coefficients = leaf.field
  rw [q, r']
  exact good.coefficients.symm

theorem count_agrees {m : ℕ} (P : FieldSlot m → Proposal N n)
    (same : leaf.field = (P none).form) :
    (BitIntegerProbeCursor.numbers N n leaf.field (width N)).count =
      MainSettledProbeCountCm.count P :=
  (BitIntegerProbeCursor.numbers_exact_form (P none) (width N) leaf.field same).count

end MainSettledSettingCm

#print axioms MainSettledSettingCm.access
#print axioms MainSettledSettingCm.counted
