/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateStationMountCm
public import Batteries.Tactic.OpenPrivate
import all PrivateStationMountCm
import all ScheduledPrivateTraceCm

@[expose] public section

/-! Initialize the chronological station on an existing saved plan. -/
noncomputable section
namespace PrivateStationFromPortsCm

open BitTape
open PrivateStationMountCm (Raw bank block localPort modulusPort schedulePort slotPort flagPort clearInput armedSource)
open private numeric arm from PrivateStationMountCm
open private schedule modulus slot from ScheduledPrivateTraceCm
open scoped Classical

set_option maxRecDepth 28000
set_option maxHeartbeats 4100000

theorem install (N : ℕ) (m : Store Raw Cell) (original : Store Compact.Stack Cell)
    (binary : original .x = Compact.bin N)
    (modulusValue : m modulusPort = TreeIO.tape (BitXCode.num N))
    (scheduleValue : m schedulePort = TreeIO.tape (TenScreenNumericCm.schedule N))
    (slotValue : m slotPort = [.bit true]) (scratchValue : m flagPort = [.bit true]) :
    ∃ work, block.Exec (bank (clearInput m) original) (bank m original) work := by
  obtain ⟨_, made⟩ := PrivateStationPortsCm.exec N
  have set := numeric.subrun made (m := bank (clearInput m) original) (s := bank (armedSource m N) original)
    (by intro i; cases i <;> simp [numeric, Link.get, bank, clearInput, binary, modulusPort, schedulePort,
      localPort, modulus, schedule, Pair.input, Pair.setup]; rfl)
    (by intro i; cases i <;> simp [numeric, Link.get, bank, armedSource, binary, modulusPort, schedulePort,
      localPort, modulus, schedule, Pair.setup])
    (by
      rintro (i | outer) h
      · have m' : i ≠ modulusPort := by intro e; subst i; simp [numeric] at h
        have s' : i ≠ schedulePort := by intro e; subst i; simp [numeric, m'] at h
        simp [bank, armedSource, m', s']
      · rfl)
  have enter : (Order.Control.one arm).Exec (bank (armedSource m N) original) (bank m original) 1 := by
    apply Order.Control.exec
    rintro (i | outer)
    · by_cases which : i = slotPort
      · subst i
        simp [arm, bank, armedSource, clearInput, slotPort, flagPort, schedulePort, modulusPort,
          localPort, slot, modulus, schedule, Cmd.act]
        exact slotValue.symm
      · by_cases active : i = flagPort
        · subst i
          simp [arm, bank, armedSource, clearInput, slotPort, flagPort, schedulePort, modulusPort,
            localPort, slot, modulus, schedule, Cmd.act]
          exact scratchValue.symm
        · by_cases number : i = modulusPort
          · subst i
            simp [arm, bank, armedSource, which, active]
            exact modulusValue.symm
          · by_cases windows : i = schedulePort
            · subst i
              simp [arm, bank, armedSource, which, active, number]
              exact scheduleValue.symm
            · simp [arm, bank, armedSource, clearInput, which, active, number, windows, Cmd.act]
    · simp [arm, bank, Cmd.act]
  exact ⟨_, set.seq enter⟩

end PrivateStationFromPortsCm

#print axioms PrivateStationFromPortsCm.install
