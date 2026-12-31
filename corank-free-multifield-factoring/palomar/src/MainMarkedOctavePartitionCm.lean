/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveLoadCm

@[expose] public section

/-! Every realized parent prime in the active interval occurs in
exactly one complete dyadic band used by the incoming load. -/
namespace MainMarkedOctavePartitionCm

open Finset
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem unique {e cut p : ℕ} (hp : p.Prime) (lo : 2^cut < p) (hi : p≤2^e) :
    ∃! k : ℕ, k∈Ico cut e ∧ p∈CompleteBandMoment.band (2^k) := by
  let k := Nat.log 2 (p-1)
  have pos : p-1≠0 := by have t := hp.two_le; omega
  have left : 2^k < p := by
    have h : 2^k≤p-1 := Nat.pow_log_le_self 2 pos
    omega
  have right : p≤2^(k+1) := by
    have h : p-1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p-1)
    omega
  have kLo : cut≤k := by
    have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lo.trans_le right)
    omega
  have kHi : k < e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (left.trans_le hi)
  refine ⟨k,⟨mem_Ico.mpr ⟨kLo,kHi⟩,mem_filter.mpr ⟨mem_Ioc.mpr ⟨left,?_⟩,hp⟩⟩,?_⟩
  · simpa only [pow_succ,mul_comm (2:ℕ)] using right
  · intro j hj
    have ⟨a,b⟩ := mem_Ioc.mp (mem_filter.mp hj.2).1
    have b' : p≤2^(j+1) := by simpa only [pow_succ,mul_comm (2:ℕ)] using b
    have first := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (left.trans_le b')
    have second := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (a.trans_le right)
    omega

end MainMarkedOctavePartitionCm

#print axioms MainMarkedOctavePartitionCm.unique
