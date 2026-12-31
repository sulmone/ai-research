/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateStationPortsCm
public import PrivatePlanMountCm
public import Batteries.Tactic.OpenPrivate
public import ScheduledPrivateTraceCm
import all ScheduledPrivateTraceCm

public section

/-! Install the actual modulus and centered windows directly on the
chronological private station, then enter the decoded acquisition. -/
noncomputable section
namespace PrivateStationMountCm

open BitTape
open scoped Classical
open PrivateArrayQuotaMountCm (Query)
open private schedule modulus slot from ScheduledPrivateTraceCm

set_option maxRecDepth 30000
set_option maxHeartbeats 5100000

abbrev Raw := PrivatePlanMountCm.Tape
abbrev Tape := Raw ⊕ Compact.Stack

@[expose] def localPort (i : ScheduledPrivateTraceCm.Tape) : Raw := .inl (.inr (.inr i))

def modulusPort : Raw := localPort modulus
def schedulePort : Raw := localPort schedule
def slotPort : Raw := localPort slot
@[expose] def flagPort : Raw := localPort (.inl (.inl (.inr .second)))

@[expose] def bank (m : Store Raw Cell) (source : Store Compact.Stack Cell) : Store Tape Cell :=
  Sum.elim m source

def clearInput (m : Store Raw Cell) : Store Raw Cell :=
  fun i => if i = modulusPort ∨ i = schedulePort ∨ i = slotPort ∨ i = flagPort then [] else m i

def armedSource (m : Store Raw Cell) (N : ℕ) : Store Raw Cell :=
  fun i =>
    if i = modulusPort then TreeIO.tape (BitXCode.num N)
    else if i = schedulePort then TreeIO.tape (TenScreenNumericCm.schedule N)
    else clearInput m i

private def numeric : Link Pair.Port Tape where
  toSlot
    | .x => some (.inr .x)
    | .arg => none
    | .first => some (.inl modulusPort)
    | .second => some (.inl schedulePort)
  fromSlot t :=
    if t = .inr .x then some .x
    else if t = .inl modulusPort then some .first
    else if t = .inl schedulePort then some .second
    else none
  forward := by
    intro i j h
    cases i <;> cases h <;> simp [modulusPort, schedulePort, localPort, modulus, schedule]
  backward := by
    intro j i h
    split_ifs at h with x m w <;> cases h
    · subst j
      rfl
    · subst j
      rfl
    · subst j
      rfl

private def arm (_ : View Tape Cell) (i : Tape) : Cmd Cell :=
  if i = .inl slotPort ∨ i = .inl flagPort then .push (.bit true) else .stay

def block := (numeric.subcall PrivateStationPortsCm.block).seq (Order.Control.one arm)

theorem install (q : Query) (knobs probe rest : BitXCode.T) (k limit cutoff : ℕ) :
    let m := PrivatePlanMountCm.literal q knobs probe rest k limit
    let source := Compact.source q.N (BitYBatch.pack k limit) cutoff
    ∃ work, block.Exec (bank (clearInput m) source) (bank m source) work := by
  intro m source
  obtain ⟨_, made⟩ := PrivateStationPortsCm.exec q.N
  have set := numeric.subrun made (m := bank (clearInput m) source) (s := bank (armedSource m q.N) source)
    (by intro i; cases i <;> simp [numeric, Link.get, bank, source, clearInput, modulusPort, schedulePort,
      localPort, modulus, schedule, Pair.input, Pair.setup, Compact.source, Compact.setup]; rfl)
    (by intro i; cases i <;> simp [numeric, Link.get, bank, source, armedSource, modulusPort, schedulePort,
      localPort, modulus, schedule, Pair.setup, Compact.source, Compact.setup])
    (by
      rintro (i | outer) h
      · have m' : i ≠ modulusPort := by intro e; subst i; simp [numeric] at h
        have s' : i ≠ schedulePort := by intro e; subst i; simp [numeric, m'] at h
        simp [bank, armedSource, m', s']
      · rfl)
  have enter : (Order.Control.one arm).Exec (bank (armedSource m q.N) source) (bank m source) 1 := by
    apply Order.Control.exec
    rintro (i | outer)
    · by_cases which : i = slotPort
      · subst i
        simp [arm, bank, armedSource, clearInput, slotPort, flagPort, schedulePort, modulusPort,
          localPort, slot, modulus, schedule]
        rfl
      · by_cases active : i = flagPort
        · subst i
          simp [arm, bank, armedSource, clearInput, slotPort, flagPort, schedulePort, modulusPort,
            localPort, slot, modulus, schedule]
          rfl
        · by_cases number : i = modulusPort
          · subst i
            simp [arm, bank, armedSource, which, active]
            rfl
          · by_cases windows : i = schedulePort
            · subst i
              simp [arm, bank, armedSource, which, active, number]
              rfl
            · simp [arm, bank, armedSource, clearInput, which, active, number, windows, Cmd.act]
    · simp [arm, bank, Cmd.act]
  exact ⟨_, set.seq enter⟩

end PrivateStationMountCm

#print axioms PrivateStationMountCm.install
