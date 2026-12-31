/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Stage3NumericMountCm
public import Wave3GPrivateTenCenteredVisit
public import Wave3GPrivateTenRows32

@[expose] public section

/-! Compute the raw proposal count and retained target from the same
binary modulus used by the centered ten-screen array. -/
noncomputable section
namespace PrivateArrayQuotaMountCm

open BitTape BitXCode BitYCost BitYFeasible

structure Query where
  N : ℕ
  bNum : ℕ
  bDen : ℕ
  slackNum : ℕ
  slackDen : ℕ
  positive : 0 < N
  bPos : 0 < bDen
  slackPos : 0 < slackDen
  bFits : bNum ≤ 3 * bDen
  rawFits : bNum * slackDen * 4620 + 3680 * bDen * slackDen + slackNum * bDen * 1155 ≤
    3 * (bDen * slackDen * 4620)

def numRaw (q : Query) :=
  q.bNum * q.slackDen * 4620 + 3680 * q.bDen * q.slackDen + q.slackNum * q.bDen * 1155

def denRaw (q : Query) := q.bDen * q.slackDen * 4620

def B (q : Query) := ScheduledThresholdCm.coefficient q.bNum q.bDen
def slack (q : Query) := ScheduledThresholdCm.coefficient q.slackNum q.slackDen

def raw (q : Query) := ScheduledThresholdCm.cutoff q.N (numRaw q) (denRaw q)
def target (q : Query) := 64 * ScheduledThresholdCm.cutoff q.N q.bNum q.bDen

theorem rawRate (q : Query) : ScheduledThresholdCm.coefficient (numRaw q) (denRaw q) =
    Wave3GPrivateTenCenteredVisit.rawRate (B q) (slack q) := by
  have bp : (q.bDen : ℚ) ≠ 0 := by exact_mod_cast q.bPos.ne'
  have sp : (q.slackDen : ℚ) ≠ 0 := by exact_mod_cast q.slackPos.ne'
  unfold numRaw denRaw B slack ScheduledThresholdCm.coefficient Wave3GPrivateTenCenteredVisit.rawRate
  push_cast
  field_simp [bp, sp]; ring

theorem raw_eq (q : Query) : raw q = Wave3GPrivateTenCenteredVisit.raw q.N (B q) (slack q) := by
  have positive : 0 < denRaw q := Nat.mul_pos (Nat.mul_pos q.bPos q.slackPos) (by decide)
  rw [raw, ScheduledThresholdCm.cutoff_eq q.N (numRaw q) (denRaw q) positive, rawRate]
  rfl

theorem target_eq (q : Query) : target q = 2 * Wave3GPrivateTenRows32.target q.N (B q) := by
  rw [target, ScheduledThresholdCm.cutoff_eq _ _ _ q.bPos]
  simp only [Wave3GPrivateTenRows32.target, ← Nat.mul_assoc]; rfl

def input (q : Query) := T.pair (num q.N) (T.pair (num q.bNum)
  (T.pair (num q.bDen) (T.pair (num q.slackNum) (num q.slackDen))))

def room (q : Query) :=
  q.N.size + q.bNum.size + q.bDen.size + q.slackNum.size + q.slackDen.size

def output (q : Query) := T.pair (num (raw q)) (num (target q))

theorem fast : Fast input room output := by
  have view : Fast input room input := Fast.input
  have N : Num input room Query.N := ⟨Small.scale.mono (fun q => by unfold room; omega), view.left⟩
  have bN : Num input room Query.bNum := ⟨Small.scale.mono (fun q => by unfold room; omega), view.right.left⟩
  have bD : Num input room Query.bDen := ⟨Small.scale.mono (fun q => by unfold room; omega), view.right.right.left⟩
  have sN : Num input room Query.slackNum :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), view.right.right.right.left⟩
  have sD : Num input room Query.slackDen :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), view.right.right.right.right⟩
  have a : Num input room numRaw := (((bN.mul sD).mul (.const 4620)).add
    (((Num.const 3680).mul bD).mul sD)).add ((sN.mul bD).mul (.const 1155))
  have b : Num input room denRaw := (bD.mul sD).mul (.const 4620)
  have r := ScheduledThresholdCm.fast N a b Query.positive (fun q => Nat.mul_pos (Nat.mul_pos q.bPos q.slackPos) (by decide)) Query.rawFits
  have c := (Num.const 64).mul (ScheduledThresholdCm.fast N bN bD Query.positive Query.bPos Query.bFits)
  exact r.fast.pair c.fast

def program := T.pair (.mk (BitYSeed.body fast) (.literal (.bit true))) .nil

def price (q : Query) :=
  TreeIO.bill program (input q) (output q) true ((room q + 2) ^ BitYSeed.exp fast + 2)

theorem exec (q : Query) :
    (TreeIO.body program).Exec (TreeIO.state (input q) true) (TreeIO.state (output q) true) (price q) :=
  TreeIO.one (Call.body ((BitYSeed.priced fast q _).mk Within.literal))

end PrivateArrayQuotaMountCm

#print axioms PrivateArrayQuotaMountCm.raw_eq
#print axioms PrivateArrayQuotaMountCm.target_eq
#print axioms PrivateArrayQuotaMountCm.exec
