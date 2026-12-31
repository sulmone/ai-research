module

public import BandParentCm

public section

/-! Check the marked algebraic root on tape before asking the screen
to factor the quotient. -/
noncomputable section
namespace ModularAnchorCm

open BitTape BitXCode BitYCost
open BitYPre (eq_apply lt_apply mod_apply and_apply)
open BitYArithmetic (mul_counted divCost)
open TreeIO (state)

structure Anchor where
  job : BandParentCm.Job
  a : ℕ
  b : ℕ
  root : ℕ

@[expose] noncomputable def Anchor.input (A : Anchor) : T :=
  .pair (num A.job.parent) (.pair (num A.a) (.pair (num A.b) (.pair (num A.root) A.job.input)))

@[expose] noncomputable def Anchor.matched (A : Anchor) : Bool :=
  decide (0 < A.job.parent) && decide (A.a % A.job.parent = A.b * A.root % A.job.parent)

@[expose] noncomputable def Anchor.ready (A : Anchor) : T := if A.matched then A.job.input else .nil

private noncomputable def parentCode := T.arg.fst
private noncomputable def pointCode := T.arg.snd.fst
private noncomputable def productCode := T.app (.app mulCode T.arg.snd.snd.fst) T.arg.snd.snd.snd.fst
private noncomputable def residue (term : T) := T.app (.app modCode term) parentCode

private noncomputable def body : T :=
  let positive := T.app (.app ltCode (.literal (num 0))) parentCode
  let check := T.app (.app eqCode (residue pointCode)) (residue productCode)
  let verdict := T.app (.app YPrograms.code.Bool.and positive) check
  .branch verdict (.literal (.pair .nil (.bit false)))
    (.mk T.arg.snd.snd.snd.snd (.literal (.bit true)))

private noncomputable def program : T := .pair body .nil

@[expose] noncomputable def Anchor.visits (A : Anchor) : ℕ :=
  A.b.size * (64 * A.root.size + 60) + divCost A.a A.job.parent +
    divCost (A.b * A.root) A.job.parent + 76 * (A.a % A.job.parent).size + 400

private theorem check_run (A : Anchor) :
    Call program A.input (.pair A.ready (.bit A.matched)) A.visits := by
  apply Call.body
  let ρ := TreeIO.frame body A.input .nil
  have old : Within .arg ρ A.input 2 := Within.arg
  have parent : Within parentCode ρ (num A.job.parent) 3 := old.left
  have point : Within pointCode ρ (num A.a) 4 := old.right.left
  have b : BitXHeap.Tree.Counted T.arg.snd.snd.fst ρ (num A.b) 5 := .fst (.snd (.snd (.fst .env)))
  have root : BitXHeap.Tree.Counted T.arg.snd.snd.snd.fst ρ (num A.root) 6 :=
    .fst (.snd (.snd (.snd (.fst .env))))
  have product := mul_counted b root
  have positive := lt_apply (Within.literal (y := num 0)) parent
  have matchResidue := eq_apply (mod_apply point parent) (mod_apply product parent)
  have guard := and_apply positive matchResidue
  change Within _ _ (.bit A.matched) _ at guard
  have room := min_le_left (A.a % A.job.parent).size (A.b * A.root % A.job.parent).size
  cases reached : A.matched
  · rw [reached] at guard
    simp only [Anchor.ready, reached, reduceCtorEq, ite_false]
    exact (guard.no Within.literal).mono (by unfold Anchor.visits; simp; omega)
  · rw [reached] at guard
    simp only [Anchor.ready, reached, ite_true]
    exact (guard.yes (old.right.right.right.right.mk Within.literal)).mono
      (by unfold Anchor.visits; simp; omega)

noncomputable def check := TreeIO.body program

noncomputable def Anchor.price (A : Anchor) :=
  TreeIO.bill program A.input A.ready A.matched A.visits

theorem check_exec (A : Anchor) :
    check.Exec (state A.input true) (state A.ready A.matched) A.price :=
  TreeIO.one (check_run A)

noncomputable def block := check.draw.seq (BandParentCm.block.again .second)

theorem rejects (A : Anchor) (miss : A.matched = false) :
    block.Exec (state A.input true) (state .nil false) [] (A.price + 1 + 1) := by
  have gate := (check_exec A).draw
  simp only [Anchor.ready, miss, reduceCtorEq, ite_false] at gate
  simpa only [block, List.nil_append] using
    gate.seq (Suspend.bypass (P := BandParentCm.block) (y := .nil))

theorem forwards (A : Anchor) (hit : A.matched = true)
    {result : T} {coins : List Bool} {work : ℕ}
    (run : BandParentCm.block.Exec (state A.job.input true) (state result false) coins work) :
    block.Exec (state A.input true) (state result false) coins (A.price + 1 + (work + 2 + 1)) := by
  have gate := (check_exec A).draw
  simp only [Anchor.ready, hit, ite_true] at gate
  simpa only [block, List.nil_append] using gate.seq (Suspend.once run)

end ModularAnchorCm

#print axioms ModularAnchorCm.check_exec
#print axioms ModularAnchorCm.rejects
#print axioms ModularAnchorCm.forwards
