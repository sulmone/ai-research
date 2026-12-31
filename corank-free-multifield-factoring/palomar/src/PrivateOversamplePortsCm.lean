/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateArchiveCapMountCm
public import Batteries.Tactic.OpenPrivate
import all PrivateArchiveCapMountCm
public import PrivateQuotaPortsCm
import all PrivateQuotaPortsCm

public section

/-! The physical pre-Main cap reads the oversample bound from the
same numerical query. Preserve the original retained threshold. -/
noncomputable section
namespace PrivateOversamplePortsCm

open BitTape BitXCode BitYCost BitYFeasible
open PrivateArrayQuotaMountCm (Query)
open PrivateArchiveCapCm (Record stream)
open PrivateArchiveCapMountCm (Base Tape live bank ledger)
open private extract arm from PrivateQuotaPortsCm
open private quotaLink quotaPort rotateLink rotatePort tallyLink tallyPort limitLink limitPort link off from PrivateArchiveCapMountCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 8100000

@[expose] def numerator (q : Query) := 2*q.bNum*q.slackDen+q.slackNum*q.bDen
@[expose] def denominator (q : Query) := 2*q.bDen*q.slackDen

abbrev Fits := {q : Query // numerator q≤3*denominator q}

@[expose] def ceiling (q : Query) := ScheduledThresholdCm.cutoff q.N (numerator q) (denominator q)

theorem ceiling_eq (q : Query) :
    ceiling q=LatePrivateCutoffs.units (PrivateArrayQuotaMountCm.B q+PrivateArrayQuotaMountCm.slack q/2) q.N := by
  have b : (q.bDen:ℚ)≠0 := by exact_mod_cast q.bPos.ne'
  have s : (q.slackDen:ℚ)≠0 := by exact_mod_cast q.slackPos.ne'
  rw [ceiling, denominator, ScheduledThresholdCm.cutoff_eq _ _ _ (Nat.mul_pos (Nat.mul_pos (by decide) q.bPos) q.slackPos)]
  congr 1
  unfold PrivateArrayQuotaMountCm.B PrivateArrayQuotaMountCm.slack
    numerator ScheduledThresholdCm.coefficient
  push_cast
  field_simp [b,s] <;> ring

@[expose] def input (q : Fits) := PrivateArrayQuotaMountCm.input q.val
@[expose] def room (q : Fits) := PrivateArrayQuotaMountCm.room q.val

@[expose] def quotas (q : Fits) :=
  T.pair (num (ceiling q.val)) (num (PrivateQuotaPortsCm.retained q.val))

private theorem fast : Fast input room quotas := by
  have v : Fast input room input := Fast.input
  have N : Num input room (fun q=>q.val.N) :=
    ⟨Small.scale.mono (fun q=>by unfold room PrivateArrayQuotaMountCm.room; omega),v.left⟩
  have bN : Num input room (fun q=>q.val.bNum) :=
    ⟨Small.scale.mono (fun q=>by unfold room PrivateArrayQuotaMountCm.room; omega),v.right.left⟩
  have bD : Num input room (fun q=>q.val.bDen) :=
    ⟨Small.scale.mono (fun q=>by unfold room PrivateArrayQuotaMountCm.room; omega),v.right.right.left⟩
  have sN : Num input room (fun q=>q.val.slackNum) :=
    ⟨Small.scale.mono (fun q=>by unfold room PrivateArrayQuotaMountCm.room; omega),v.right.right.right.left⟩
  have sD : Num input room (fun q=>q.val.slackDen) :=
    ⟨Small.scale.mono (fun q=>by unfold room PrivateArrayQuotaMountCm.room; omega),v.right.right.right.right⟩
  have a : Num input room (fun q=>numerator q.val) :=
    (((Num.const 2).mul bN).mul sD).add (sN.mul bD)
  have b : Num input room (fun q=>denominator q.val) := ((Num.const 2).mul bD).mul sD
  have c := ScheduledThresholdCm.fast N a b (fun q=>q.val.positive)
    (fun q=>Nat.mul_pos (Nat.mul_pos (by decide) q.val.bPos) q.val.slackPos) (fun q=>q.property)
  have target := (Num.const 64).mul
    (ScheduledThresholdCm.fast N bN bD (fun q=>q.val.positive) (fun q=>q.val.bPos) (fun q=>q.val.bFits))
  exact c.fast.pair (target.div (.const 2)).fast

private def packed := T.pair (.mk (BitYSeed.body fast) (.literal (.bit false))) .nil

def block := ((Order.Control.one arm).seq (TreeIO.body packed)).seq (Pair.block extract)

private theorem decode (q : Fits) :
    (Pair.block extract).Exec (TreeIO.state (quotas q) false)
      (Pair.setup (TreeIO.tape (quotas q)) [] (Compact.bin (ceiling q.val))
        (Compact.bin (PrivateQuotaPortsCm.retained q.val)))
      (Pair.cost (TreeIO.token (quotas q)) 0
        (BitZGate.fuel extract (TreeIO.token (quotas q)) 0 (40*TreeIO.width (quotas q)+15))
        (ceiling q.val) (PrivateQuotaPortsCm.retained q.val)) := by
  let x := quotas q
  let e := BitXCursor.Heap.inputCode (TreeIO.token x) 0 []
  have input : Within (.fst .env) e (num (TreeIO.token x)) 2 := Within.env.left
  rw [TreeIO.number] at input
  have read := TreeIO.reads x [] .nil
  rw [List.append_nil] at read
  have returned : Within extract e (.pair (num (ceiling q.val))
      (num (PrivateQuotaPortsCm.retained q.val))) (40*TreeIO.width x+15) :=
    (Within.app Within.literal input read).left.mono (by omega)
  have seen := Pair.exec returned
  rw [Pair.input,Pair.output,TreeIO.bin_token] at seen
  exact seen

def prepare_price (q : Fits) :=
  (1+1+TreeIO.bill packed (input q) (quotas q) false ((room q+2)^BitYSeed.exp fast+2))+1+
    Pair.cost (TreeIO.token (quotas q)) 0
      (BitZGate.fuel extract (TreeIO.token (quotas q)) 0 (40*TreeIO.width (quotas q)+15))
      (ceiling q.val) (PrivateQuotaPortsCm.retained q.val)

theorem prepare (q : Fits) : block.Exec (TreeIO.state (input q) false)
    (Pair.setup (TreeIO.tape (quotas q)) [] (Compact.bin (ceiling q.val))
      (Compact.bin (PrivateQuotaPortsCm.retained q.val))) (prepare_price q) := by
  have ready := Order.Control.exec arm (TreeIO.state (input q) false) (TreeIO.state (input q) true)
    (by intro i; cases i <;> rfl)
  have call : Call packed (input q) (.pair (quotas q) (.bit false))
      ((room q+2)^BitYSeed.exp fast+2) :=
    Call.body ((BitYSeed.priced fast q _).mk Within.literal)
  exact (ready.seq (TreeIO.one call)).seq (decode q)

def trim : Block Tape :=
  ((rotateLink.subcall PrivateRowChronologyCm.flush).seq (tallyLink.subcall Expand.block)).seq
    (limitLink.subcall PrivateArchiveCapCm.block)

@[expose] def trim_price (c : ℕ) (rs : List Record) :=
  (((stream rs).length+1)+1+Expand.price c.size c)+1+((stream (rs.take c)).length+1)

theorem trim_exec (m : Store Base Cell) (c retained : ℕ) (rs : List Record)
    (saved : m ledger=(stream rs).reverse) :
    let cut := rs.take c
    let new := live m (m PrivateArchiveCapMountCm.numerical) (stream cut).reverse
    trim.Exec (bank m (Compact.bin c) (Compact.bin retained) [] [])
      (bank new (Compact.bin c) (Compact.bin retained)
        (Arena.tally (c-rs.length)) (stream (rs.drop c))) (trim_price c rs) := by
  intro cut new
  let quota := m PrivateArchiveCapMountCm.numerical
  let h := Compact.bin c
  let small := Compact.bin retained
  let second := bank (live m quota []) h small [] (stream rs)
  let counted := bank (live m quota []) h small (Arena.tally c) (stream rs)
  let dest := bank new h small (Arena.tally (c-rs.length)) (stream (rs.drop c))
  have ordered := rotateLink.subrun (PrivateRowChronologyCm.flush_exec (stream rs) [])
    (m := bank m h small [] []) (s := second)
    (by
      intro i
      cases i <;> simp [Link.get,rotateLink,link,rotatePort,bank,ledger,saved.symm,PrivateRowChronologyCm.bank])
    (by
      intro i
      cases i <;> simp [Link.get,rotateLink,link,rotatePort,second,bank,live,ledger,
        PrivateArchiveCapMountCm.numerical,PrivateRowChronologyCm.bank])
    (by
      rintro (i | j) reject
      · have unchanged : i≠ledger := fun e => off _ _ reject false (congrArg Sum.inl e.symm)
        by_cases h : i = PrivateArchiveCapMountCm.numerical
        · subst i; simp [second,bank,live,unchanged,quota]
        · simp [second,bank,live,unchanged,quota,h]
      · cases j <;> first | rfl | exact (off _ _ reject true rfl).elim)
  have expanded := tallyLink.subrun (Expand.exec (Nat.lt_size_self c))
    (m := second) (s := counted)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (_ | j) reject
      · rfl
      · cases j <;> first | rfl | exact (off _ _ reject true rfl).elim)
  have limited := limitLink.subrun (PrivateArchiveCapCm.exec c rs [])
    (m := counted) (s := dest)
    (by
      intro i
      cases i <;> simp [Link.get,limitLink,link,limitPort,counted,bank,live,ledger,
        PrivateArchiveCapMountCm.numerical,PrivateArchiveCapCm.bank])
    (by
      intro i
      cases i <;> simp [Link.get,limitLink,link,limitPort,dest,new,bank,live,ledger,
        PrivateArchiveCapMountCm.numerical,PrivateArchiveCapCm.bank,cut])
    (by
      rintro (i | j) reject
      · have unchanged : i≠ledger := fun e => off _ _ reject .dst (congrArg Sum.inl e.symm)
        simp [counted,dest,new,bank,live,unchanged,quota]
      · cases j <;> first | rfl | exact (off _ _ reject .src rfl).elim | exact (off _ _ reject .count rfl).elim)
  exact (ordered.seq expanded).seq limited


def stage : Block Tape := (quotaLink.subcall block).seq trim

def stage_price (q : Fits) (rs : List Record) := prepare_price q+1+trim_price (ceiling q.val) rs

theorem staged (m : Store Base Cell) (q : Fits) (rs : List Record)
    (asked : m PrivateArchiveCapMountCm.numerical=TreeIO.tape (input q))
    (saved : m ledger=(stream rs).reverse) :
    let c := ceiling q.val
    let new := live m (TreeIO.tape (quotas q)) (stream (rs.take c)).reverse
    stage.Exec (bank m [] [] [] [])
      (bank new (Compact.bin c) (Compact.bin (PrivateQuotaPortsCm.retained q.val))
        (Arena.tally (c-rs.length)) (stream (rs.drop c))) (stage_price q rs) := by
  intro c new
  let quota := TreeIO.tape (quotas q)
  let h := Compact.bin c
  let small := Compact.bin (PrivateQuotaPortsCm.retained q.val)
  let first := live m quota (stream rs).reverse
  have schedule := quotaLink.subrun (prepare q) (m := bank m [] [] [] [])
    (s := bank first h small [] [])
    (by intro i; cases i <;> first | rfl | exact asked.symm)
    (by
      intro i
      cases i <;> simp [Link.get,quotaLink,link,quotaPort,first,bank,live,quota,h,small,c,Pair.setup])
    (by
      rintro (i | j) reject
      · have unchanged : i≠PrivateArchiveCapMountCm.numerical :=
          fun e=>off _ _ reject .x (congrArg Sum.inl e.symm)
        by_cases atLedger : i=ledger
        · subst i
          simp [first,bank,live,PrivateArchiveCapMountCm.numerical,ledger,←saved]
        · simp [first,bank,live,unchanged,atLedger]
      · cases j <;> first | rfl | exact (off _ _ reject .first rfl).elim | exact (off _ _ reject .second rfl).elim)
  have savedFirst : first ledger=(stream rs).reverse := rfl
  have chosen := trim_exec first c (PrivateQuotaPortsCm.retained q.val) rs savedFirst
  have same : live first (first PrivateArchiveCapMountCm.numerical) (stream (rs.take c)).reverse=new := by
    funext i
    by_cases H : i=PrivateArchiveCapMountCm.numerical
    · subst i; rfl
    · by_cases L : i=ledger
      · subst i; rfl
      · simp [first,new,live,H,L]
  have chosen' : trim.Exec (bank first (Compact.bin c) (Compact.bin (PrivateQuotaPortsCm.retained q.val)) [] [])
      (bank (live first (first PrivateArchiveCapMountCm.numerical) (stream (rs.take c)).reverse)
        (Compact.bin c) (Compact.bin (PrivateQuotaPortsCm.retained q.val))
        (Arena.tally (c - rs.length)) (stream (rs.drop c))) (trim_price c rs) := chosen
  rw [same] at chosen'
  exact schedule.seq chosen'

end PrivateOversamplePortsCm

#print axioms PrivateOversamplePortsCm.ceiling_eq
#print axioms PrivateOversamplePortsCm.prepare
#print axioms PrivateOversamplePortsCm.trim_exec
#print axioms PrivateOversamplePortsCm.staged
