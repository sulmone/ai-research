/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateAcquisitionCm
public import PrivateArchiveCapCm
public import PrivateQuotaPortsCm

public section

/-! Cut the actual private archive at the scheduled 64-fold ceiling and
preserve the binary 32-fold threshold for the later completion gate. -/
noncomputable section
namespace PrivateArchiveCapMountCm

open BitTape BitXCode
open PrivateArrayQuotaMountCm (Query output target)
open PrivateArchiveCapCm (Record stream)
open scoped Classical

set_option maxRecDepth 30000
set_option maxHeartbeats 5900000

abbrev Base := PrivateAcquisitionCm.Tape

inductive Extra where
  | argument | ceiling | minimum | tally | chronological
  deriving DecidableEq

@[expose] instance : Fintype Extra :=
  ⟨{.argument, .ceiling, .minimum, .tally, .chronological}, by intro i; cases i <;> simp⟩

abbrev Tape := Base ⊕ Extra

@[expose] def numerical : Base := .inl (.inr .x)
@[expose] def ledger : Base := .inr (.inr (.inl (.inr ())))

@[expose] def live (m : Store Base Cell) (numbers rows : List Cell) : Store Base Cell :=
  fun i => if i = numerical then numbers else if i = ledger then rows else m i

@[expose] def bank (m : Store Base Cell) (ceil minimum tally chronology : List Cell) : Store Tape Cell
  | .inl i => m i
  | .inr .argument => []
  | .inr .ceiling => ceil
  | .inr .minimum => minimum
  | .inr .tally => tally
  | .inr .chronological => chronology

private def quotaPort : Pair.Port → Tape
  | .x => .inl numerical
  | .arg => .inr .argument
  | .first => .inr .ceiling
  | .second => .inr .minimum

private def tallyPort : Bool → Tape
  | false => .inr .ceiling
  | true => .inr .tally

private def rotatePort : Bool → Tape
  | false => .inl ledger
  | true => .inr .chronological

private def limitPort : PrivateArchiveCapCm.Port → Tape
  | .src => .inr .chronological
  | .dst => .inl ledger
  | .count => .inr .tally

private def link {I : Type} (f : I → Tape) (inj : Function.Injective f) : Link I Tape where
  toSlot i := some (f i)
  fromSlot t := if h : ∃ i, f i = t then some (Classical.choose h) else none
  forward := by
    intro i t h
    cases h
    have found : ∃ j, f j = f i := ⟨i, rfl⟩
    rw [dite_eq_left found, Option.some.injEq]
    exact inj (Classical.choose_spec found)
  backward := by
    intro t i h
    by_cases found : ∃ j, f j = t
    · rw [dite_eq_left found] at h
      exact congrArg some (Option.some.inj h ▸ Classical.choose_spec found)
    · simp [found] at h

private theorem off {I : Type} (f : I → Tape) (inj : Function.Injective f)
    {t : Tape} (missing : (link f inj).fromSlot t = none) (i : I) : f i ≠ t := by
  intro eq
  have found : ∃ j, f j = t := ⟨i, eq⟩
  simp [link, found] at missing

private def quotaLink := link quotaPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def tallyLink := link tallyPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def rotateLink := link rotatePort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def limitLink := link limitPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

def block :=
  (((quotaLink.subcall PrivateQuotaPortsCm.block).seq (rotateLink.subcall PrivateRowChronologyCm.flush)).seq
    (tallyLink.subcall Expand.block)).seq (limitLink.subcall PrivateArchiveCapCm.block)

theorem exec (m : Store Base Cell) (q : Query) (rs : List Record)
    (asked : m numerical = TreeIO.tape (output q))
    (saved : m ledger = (stream rs).reverse) :
    let cut := rs.take (target q)
    let new := live m (TreeIO.tape (PrivateQuotaPortsCm.quotas q)) (stream cut).reverse
    ∃ work, block.Exec (bank m [] [] [] [])
      (bank new (Compact.bin (target q)) (Compact.bin (PrivateQuotaPortsCm.retained q))
        (Arena.tally (target q - rs.length)) (stream (rs.drop (target q)))) work := by
  intro cut new
  let c := target q
  let quota := TreeIO.tape (PrivateQuotaPortsCm.quotas q)
  let h := Compact.bin c
  let small := Compact.bin (PrivateQuotaPortsCm.retained q)
  let first := bank (live m quota (stream rs).reverse) h small [] []
  let second := bank (live m quota []) h small [] (stream rs)
  let counted := bank (live m quota []) h small (Arena.tally c) (stream rs)
  let dest := bank new h small (Arena.tally (c - rs.length)) (stream (rs.drop c))
  obtain ⟨_, computed⟩ := PrivateQuotaPortsCm.exec q
  have schedule := quotaLink.subrun computed (m := bank m [] [] [] []) (s := first)
    (by intro i; cases i <;> first | rfl | exact asked.symm)
    (by intro i; cases i <;> simp [Link.get, quotaLink, link, quotaPort, first, bank, live, quota, h, small, c, Pair.setup])
    (by
      rintro (i | j) reject
      · have unchanged : i ≠ numerical := fun e => off _ _ reject .x (congrArg Sum.inl e.symm)
        by_cases atLedger : i = ledger
        · subst i
          simp [first, bank, live, numerical, ledger, ← saved]
        · simp [first, bank, live, unchanged, atLedger]
      · cases j <;> first | rfl | exact (off _ _ reject .first rfl).elim | exact (off _ _ reject .second rfl).elim)
  have ordered := rotateLink.subrun (PrivateRowChronologyCm.flush_exec (stream rs) [])
    (m := first) (s := second)
    (by
      intro i
      cases i <;> simp [Link.get, rotateLink, link, rotatePort, first, bank, live, numerical, ledger,
        PrivateRowChronologyCm.bank])
    (by
      intro i
      cases i <;> simp [Link.get, rotateLink, link, rotatePort, second, bank, live, numerical, ledger,
        PrivateRowChronologyCm.bank])
    (by
      rintro (i | j) reject
      · have unchanged : i ≠ ledger := fun e => off _ _ reject false (congrArg Sum.inl e.symm)
        simp [first, second, bank, live, unchanged]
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
      cases i <;> simp [Link.get, limitLink, link, limitPort, counted, bank, live, numerical, ledger,
        PrivateArchiveCapCm.bank])
    (by
      intro i
      cases i <;> simp [Link.get, limitLink, link, limitPort, dest, new, bank, live, numerical, ledger,
        PrivateArchiveCapCm.bank, c, cut])
    (by
      rintro (i | j) reject
      · have unchanged : i ≠ ledger := fun e => off _ _ reject .dst (congrArg Sum.inl e.symm)
        simp [counted, dest, new, bank, live, unchanged, quota]
      · cases j <;> first | rfl | exact (off _ _ reject .src rfl).elim | exact (off _ _ reject .count rfl).elim)
  exact ⟨_, ((schedule.seq ordered).seq expanded).seq limited⟩

end PrivateArchiveCapMountCm

#print axioms PrivateArchiveCapMountCm.exec
