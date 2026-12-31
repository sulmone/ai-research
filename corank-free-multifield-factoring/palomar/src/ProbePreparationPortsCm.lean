/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ProbeBookEntryCm

public section

/-! Produce the exact serialized probe request prefix and the unary
probe clock from the runtime numeric configuration. -/
noncomputable section
namespace ProbePreparationPortsCm

open BitTape BitXCode BitYCost
open BitXHeap (value)
open BitTape.Compact (bin)

set_option maxRecDepth 30000
set_option maxHeartbeats 3800000

@[expose] def packet (N n A fuel : ℕ) :=
  T.pair (num N) (.pair (num n) (.pair (num A) (num fuel)))

@[expose] def prefixWord (N n A : ℕ) : List Bool :=
  false :: (TreeIO.word (num N) ++ false :: (TreeIO.word (num n) ++ false :: TreeIO.word (num A)))

private theorem prefix_size (N n A : ℕ) :
    (value (prefixWord N n A)).size = (prefixWord N n A).length := by
  obtain ⟨last, ending⟩ := TreeIO.ends (num A)
  have full : prefixWord N n A =
      (false :: TreeIO.word (num N) ++ false :: TreeIO.word (num n) ++ false :: last) ++ [true] := by
    simp only [prefixWord, ending, List.append_assoc, List.cons_append]
  rw [full, BitYBatch.size_high_bit]
  simp [Nat.add_assoc]

theorem prefix_bin (N n A : ℕ) :
    bin (value (prefixWord N n A)) = ProbeBookEntryCm.inputPrefix N n A := by
  rw [bin, prefix_size, BitXHeap.encode_value]
  simp [prefixWord, ProbeBookEntryCm.inputPrefix, TreeIO.tape, bits, List.append_assoc]

private def write (x tail : T) := T.app (.literal (.pair TreeIO.write .nil)) (.mk x tail)

private def push (x tail : T) := T.mk (.literal (.bit false)) (write x tail)

private def makeBody : T :=
  let head := push T.arg.fst (push T.arg.snd.fst (push T.arg.snd.snd.fst (.literal .nil)))
  .mk head T.arg.snd.snd.snd

private def inputCode : T := .fst (.app (.literal (.pair TreeIO.parse .nil)) T.env.fst)

def code : T := .app (.lam makeBody) inputCode

@[expose] def room (N n A fuel : ℕ) :=
  40 * (TreeIO.width (packet N n A fuel) + TreeIO.width (num N) +
    TreeIO.width (num n) + TreeIO.width (num A)) + 100

private theorem push_exec {x tail v e : T} {bs : List Bool} {a b : ℕ}
    (head : Within x e v a) (rest : Within tail e (.bits bs) b) :
    Within (push x tail) e (.bits (false :: (TreeIO.word v ++ bs))) (a+b+40*TreeIO.width v+6) := by
  have run := Within.app Within.literal (head.mk rest) (TreeIO.writes v bs .nil)
  exact (Within.literal.mk run).mono (by omega)

theorem counted (N n A fuel : ℕ) :
    Within code (BitXCursor.Heap.inputCode (TreeIO.token (packet N n A fuel)) 0 [])
      (.pair (num (value (prefixWord N n A))) (num fuel)) (room N n A fuel) := by
  let x := packet N n A fuel
  let e := BitXCursor.Heap.inputCode (TreeIO.token x) 0 []
  have read : Within T.env.fst e (num (TreeIO.token x)) 2 := Within.env.left
  rw [TreeIO.number] at read
  have parser := TreeIO.reads x [] .nil
  rw [List.append_nil] at parser
  have parsed := (Within.app Within.literal read parser).left
  let ctx := TreeIO.frame makeBody x e
  have v : Within .arg ctx x 2 := Within.arg
  have rest := push_exec v.right.right.left (Within.literal (y := T.bits []))
  have middle := push_exec v.right.left rest
  have head := push_exec v.left middle
  have num_prefix : T.bits (prefixWord N n A) = num (value (prefixWord N n A)) := by
    rw [num, prefix_size, BitXHeap.encode_value]
  simp only [List.append_nil] at head
  change Within _ ctx (T.bits (prefixWord N n A)) _ at head
  rw [num_prefix] at head
  exact (Within.app Within.lam parsed (head.mk v.right.right.right)).mono (by unfold room; have hx : TreeIO.width x = TreeIO.width (packet N n A fuel) := rfl; omega)

abbrev Tape := Pair.Port ⊕ Unit

@[expose] def bank (p : Store Pair.Port Cell) (clock : List Cell) : Store Tape Cell :=
  Sum.elim p (fun _ => clock)

private def converter : Link Pair.Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def expand : Link Bool Tape where
  toSlot | false => some (.inl .second) | true => some (.inr ())
  fromSlot | .inl .second => some false | .inr () => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i | u) j h
    · cases i <;> cases h
      rfl
    · cases u
      cases h
      rfl

def block := (converter.subcall (Pair.block code)).seq (expand.subcall Expand.block)

theorem exec (N n A fuel : ℕ) :
    let x := TreeIO.tape (packet N n A fuel)
    ∃ work, block.Exec (bank (Pair.setup x [] [] []) [])
      (bank (Pair.setup x [] (ProbeBookEntryCm.inputPrefix N n A) (bin fuel)) (Arena.tally fuel)) work := by
  intro x
  let mid := Pair.setup x [] (ProbeBookEntryCm.inputPrefix N n A) (bin fuel)
  have converted := Pair.exec (counted N n A fuel)
  rw [Pair.input, Pair.output, TreeIO.bin_token, prefix_bin] at converted
  have made := converter.subrun converted (m := bank (Pair.setup x [] [] []) []) (s := bank mid [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have armed := expand.subrun (Expand.exec (Nat.lt_size_self fuel))
    (m := bank mid []) (s := bank mid (Arena.tally fuel))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (_ | u) h; rfl; cases u; cases h)
  exact ⟨_, made.seq armed⟩

end ProbePreparationPortsCm

#print axioms ProbePreparationPortsCm.prefix_bin
#print axioms ProbePreparationPortsCm.exec
