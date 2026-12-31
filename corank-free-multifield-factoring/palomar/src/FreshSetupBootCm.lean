module

public import Stage3NumericMountCm
public import BitTapeOpenBoot
import all BitTapeOpenBoot

public section

/-! Load the fresh numeric configuration through the ordinary compact
entry point, retaining the original input and both budget words. -/
noncomputable section
namespace FreshSetupBootCm

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open BitTape BitXCode BitYCost
open BitTape.Compact (Stack setup source bin)
open Stage3NumericMountCm (Query)

structure Knobs where
  degreeNumerator : ℕ
  degreeDenominator : ℕ
  countNumerator : ℕ
  countDenominator : ℕ
  degreeDenominatorPos : 0 < degreeDenominator
  degreeBound : degreeNumerator ≤ 2 * degreeDenominator
  countDenominatorPos : 0 < countDenominator
  countBound : countNumerator ≤ 3 * countDenominator

@[expose] def Knobs.query (K : Knobs) (N : ℕ) (pos : 0 < N) : Query :=
  ⟨N, K.degreeNumerator, K.degreeDenominator, K.countNumerator, K.countDenominator, pos,
    K.degreeDenominatorPos, K.degreeBound, K.countDenominatorPos, K.countBound⟩

@[expose] def Knobs.tail (K : Knobs) := T.pair (num K.degreeNumerator) (.pair (num K.degreeDenominator)
  (.pair (num K.countNumerator) (num K.countDenominator)))

@[expose] def Knobs.input (K : Knobs) (N : ℕ) := T.pair (num N) K.tail

@[expose] def code (K : Knobs) : T :=
  .mk (.app (.literal (.pair TreeIO.write .nil))
    (.mk (.mk T.env.fst (.literal K.tail)) (.literal .nil))) (.literal (num 1))

@[expose] def visits (K : Knobs) (N : ℕ) := 40 * TreeIO.width (K.input N) + 16

private theorem counted (K : Knobs) (N index : ℕ) :
    Within (code K) (BitXCursor.Heap.inputCode N index [])
      (.pair (num (TreeIO.token (K.input N))) (num 1)) (visits K N) := by
  have n : Within T.env.fst (BitXCursor.Heap.inputCode N index []) (num N) 2 := Within.env.left
  have config := n.mk (Within.literal (y := K.tail))
  have write := TreeIO.writes (K.input N) [] .nil
  rw [List.append_nil] at write
  have encoded := Within.app Within.literal (config.mk Within.literal) write
  rw [← TreeIO.number] at encoded
  exact (encoded.mk Within.literal).mono (by unfold visits; omega)

@[expose] def inner (K : Knobs) := OpenBoot.copy.seq (OpenBoot.wire.subcall (Pair.block (code K)))

@[expose] def boot (K : Knobs) : Block Stack := Mod.Mount.hide (inner K)

@[expose] def configured (N index cutoff : ℕ) (value : T) (passed : Bool := true) :=
  setup (bin N) (bin index) (bin cutoff) [] (TreeIO.tape value) (bin passed.toNat)

@[expose] def bootPrice (K : Knobs) (N index : ℕ) :=
  3 * index.size + 5 + Pair.cost N index (BitZGate.fuel (code K) N index (visits K N))
    (TreeIO.token (K.input N)) 1

theorem boot_exec (K : Knobs) (N index cutoff : ℕ) :
    (boot K).Exec (source N index cutoff) (configured N index cutoff (K.input N)) (bootPrice K N index) := by
  let m := Block.fill Unit (source N index cutoff)
  let s : Store OpenBoot.Wide Cell := Sum.elim (source N index cutoff) (fun _ => bin index)
  let z := Block.fill Unit (configured N index cutoff (K.input N))
  have copy : OpenBoot.copy.Exec m s (3 * (bin index).length + 4) :=
    Block.copy_exec _ _ Sum.inl_ne_inr rfl rfl rfl (by
      rintro (i | right) h
      · rfl
      · cases right; exact (h rfl).elim)
  have run := (OpenBoot.wire).subrun (Pair.exec (counted K N index)) (m := s) (s := z)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> first | rfl | exact TreeIO.bin_token _)
    (by
      rintro (i | right) h
      · cases i <;> first | rfl | cases h
      · cases right; cases h)
  apply Mod.Mount.hide_exec (P := inner K)
  exact (copy.seq run).mono (by simp only [bootPrice, Compact.bin_len]; omega)

private def numericLink : Link Pair.Port Stack where
  toSlot | .x => some .d | .arg => none | .first => some .clock | .second => some .flag
  fromSlot | .d => some .x | .clock => some .first | .flag => some .second | _ => none
  forward := by intro i port h; cases i <;> cases h <;> rfl
  backward := by intro port i h; cases port <;> cases h <;> rfl

def numeric (K : Knobs) := (boot K).seq (numericLink.subcall Stage3NumericMountCm.block)

@[expose] def numericPrice (K : Knobs) (N index : ℕ) (pos : 0 < N) :=
  let q := K.query N pos
  bootPrice K N index + 1 +
    TreeIO.bill Stage3NumericMountCm.code (Stage3NumericMountCm.input q)
      (Stage3NumericMountCm.plan q) true ((Stage3NumericMountCm.width q + 2) ^ Stage3NumericMountCm.power)

theorem numeric_exec (K : Knobs) (N index cutoff : ℕ) (pos : 0 < N) :
    (numeric K).Exec (source N index cutoff)
      (configured N index cutoff (Stage3NumericMountCm.plan (K.query N pos)))
      (numericPrice K N index pos) := by
  let q := K.query N pos
  have configure := numericLink.subrun (Stage3NumericMountCm.exec q)
    (m := configured N index cutoff (K.input N))
    (s := configured N index cutoff (Stage3NumericMountCm.plan q))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  exact (boot_exec K N index cutoff).seq configure

theorem coppersmith_exec (K : Knobs) (N k : ℕ) (pos : 0 < N) :
    (numeric K).Exec (source N (BitTapeClockCm.packedIndex k N) (BitYCutoffCm.f k N))
      (configured N (BitTapeClockCm.packedIndex k N) (BitYCutoffCm.f k N)
        (Stage3NumericMountCm.plan (K.query N pos)))
      (numericPrice K N (BitTapeClockCm.packedIndex k N) pos) :=
  numeric_exec K N (BitTapeClockCm.packedIndex k N) (BitYCutoffCm.f k N) pos

end FreshSetupBootCm

#print axioms FreshSetupBootCm.coppersmith_exec
