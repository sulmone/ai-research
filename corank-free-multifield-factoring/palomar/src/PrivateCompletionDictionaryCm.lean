module

public import PrivateCompletionMaskCm
public import BitTapePackDecoder
import all BitTapePackDecoder

public section

/-! Assemble the actual tagged certificate frames once and build the
persistent prime-keyed trie in a single counted tree call. -/
noncomputable section
namespace PrivateCompletionDictionaryCm

open BitTape BitXCode BitYCost BitTape.Packing
open BitYPrivate (listTree)
open PrivateCompletionMaskCm (Certificate dictionary find)

set_option maxRecDepth 30000
set_option maxHeartbeats 750000

structure ReachedTag (valid : ℕ → T → Prop) where
  prime : ℕ
  witness : T
  reached : valid prime witness

@[expose] def ReachedTag.record {valid : ℕ → T → Prop} (r : ReachedTag valid) : Certificate :=
  (r.prime, r.witness)

@[expose] def records {valid : ℕ → T → Prop} (rs : List (ReachedTag valid)) :=
  rs.map ReachedTag.record

@[expose] def record (r : Certificate) : T := .pair (num r.1) r.2

@[expose] def frames (rs : List Certificate) := batch record rs

@[expose] def tree (rs : List Certificate) := listTree record rs

private def buildBody : T :=
  let tail := T.app .self T.arg.snd
  let entry := T.arg.fst
  let payload := entry.snd.mk (.literal .nil)
  .branch .arg (.literal .nil) (.app (.lam BitYTrie.writeBody) (tail.mk (entry.fst.mk payload)))

def program : T := .pair (.mk (.app (.lam buildBody) .arg) (.literal (.bit false))) .nil

@[expose] def buildFee : List Certificate → ℕ
  | [] => 5
  | x::xs => buildFee xs + 41*x.1.size + 40

private theorem build_counted (rs : List Certificate) (cap : T) :
    Within buildBody (TreeIO.frame buildBody (tree rs) cap) (dictionary rs) (buildFee rs) := by
  induction rs with
  | nil => exact (Within.arg.no Within.literal).mono (by decide)
  | cons c cs ih =>
    let env := TreeIO.frame buildBody (tree (c::cs)) cap
    have inTree : Within .arg env (.pair (record c) (tree cs)) 2 := Within.arg
    have tail := Within.app Within.self inTree.right ih
    have writeArg := tail.mk (inTree.left.left.mk (inTree.left.right.mk (Within.literal (y := T.nil))))
    have put : Within
        (T.app (.lam BitYTrie.writeBody)
          ((T.app .self T.arg.snd).mk (T.arg.fst.fst.mk (T.arg.fst.snd.mk (.literal .nil)))))
        env (BitYTrie.write (dictionary cs) c.1 (.pair c.2 .nil)) (buildFee cs + 41*c.1.size + 37) := by
      obtain ⟨steps, bound, arg⟩ := writeArg
      exact ⟨_, by omega, BitYTrie.write_app arg⟩
    exact (inTree.yes put).mono (by simp only [buildFee]; omega)

theorem counted (rs : List Certificate) :
    Call program (tree rs) (.pair (dictionary rs) (.bit false)) (buildFee rs + 8) := by
  apply Call.body
  exact ((Within.app Within.lam Within.arg (build_counted rs _)).mk Within.literal).mono (by omega)

inductive Extra where
  | source | reversed
  deriving DecidableEq

@[expose] instance : Fintype Extra :=
  ⟨{.source,.reversed}, by intro i; cases i <;> simp⟩

abbrev Tape := Pair.Port ⊕ Extra

@[expose] def bank (p : Store Pair.Port Cell) (source reversed : List Cell) : Store Tape Cell
  | .inl i => p i
  | .inr .source => source
  | .inr .reversed => reversed

private inductive PC where
  | tag | copy | done
  deriving DecidableEq

private instance : Fintype PC :=
  ⟨{.tag, .copy, .done}, by intro i; cases i <;> simp⟩

private def command (source reversed : Cmd Cell) : Tape → Cmd Cell
  | .inl _ => .stay
  | .inr .source => source
  | .inr .reversed => reversed

private def assembleRule : Rule Tape Cell PC
  | .tag, v =>
    if (v (.inr .source)).isNone then (.done, command .stay (.push (.bit true)))
    else (.copy, command .stay (.push (.bit false)))
  | .copy, v =>
    match v (.inr .source) with
    | some .last => (.tag, command .pop .stay)
    | some c => (.copy, command .pop (.push c))
    | none => (.done, command .stay .stay)
  | .done, _ => (.done, command .stay .stay)

private theorem assemble_stopped : Stopped assembleRule .done := by
  intro _
  change (PC.done, command .stay .stay) = (PC.done, fun _ => Cmd.stay)
  apply congrArg (fun c => (PC.done,c))
  funext i
  rcases i with (_|i)
  · rfl
  · cases i <;> rfl

private def assemble := (Sweep.identity Tape).call assembleRule .tag .done assemble_stopped

private theorem readCells (p : Store Pair.Port Cell) (data : List Cell) (clean : Cell.last ∉ data)
    (rest rev : List Cell) :
    Runs assembleRule .copy (bank p (data ++ Cell.last :: rest) rev) .tag
      (bank p rest (data.reverse ++ rev)) (data.length+1) := by
  induction data generalizing rev with
  | nil =>
    exact Runs.one rfl (by rintro (_|i); rfl; cases i <;> rfl)
  | cons c cs ih =>
    have valid : c ≠ Cell.last := fun eq => clean (by simp [eq])
    have step : Runs assembleRule .copy (bank p ((c::cs) ++ Cell.last :: rest) rev) .copy
        (bank p (cs ++ Cell.last :: rest) (c::rev)) 1 := by
      cases c <;> first
        | exact Runs.one rfl (by rintro (_|i); rfl; cases i <;> rfl)
        | exact (valid rfl).elim
    have later := ih (fun mem => clean (List.mem_cons_of_mem _ mem)) (c::rev)
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using step.trans later

@[expose] def assembleFee (rs : List Certificate) := (frames rs).length + rs.length + 1

private theorem assembles (p : Store Pair.Port Cell) (rs : List Certificate) (rev : List Cell) :
    Runs assembleRule .tag (bank p (frames rs) rev) .done
      (bank p [] ((TreeIO.tape (tree rs)).reverse ++ rev)) (assembleFee rs) := by
  induction rs generalizing rev with
  | nil =>
    exact Runs.one rfl (by rintro (_|i); rfl; cases i <;> rfl)
  | cons c cs ih =>
    let word := TreeIO.tape (record c)
    have framed : frames (c::cs) = word ++ Cell.last :: frames cs := by
      simp only [frames, batch, List.flatMap_cons, Packing.segment, word, List.append_assoc, List.singleton_append]
    have clean : Cell.last ∉ word := by simp [word, TreeIO.tape, bits]
    have begin : Runs assembleRule .tag (bank p (frames (c::cs)) rev) .copy
        (bank p (frames (c::cs)) (.bit false :: rev)) 1 := by
      rw [framed]
      cases word <;> exact Runs.one rfl (by rintro (_|i); rfl; cases i <;> rfl)
    have read := readCells p word clean (frames cs) (.bit false :: rev)
    rw [← framed] at read
    have after := ih (word.reverse ++ .bit false :: rev)
    have complete := (begin.trans read).trans after
    have out : TreeIO.tape (tree (c::cs)) = .bit false :: (word ++ TreeIO.tape (tree cs)) :=
      Walk.pair_tape (record c) (tree cs)
    simpa only [out, assembleFee, framed, List.length_append, List.length_cons, List.reverse_cons,
      List.reverse_append, List.append_assoc, List.singleton_append, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using complete

private def rotateLink : Link Bool Tape where
  toSlot | false => some (.inr .reversed) | true => some (.inl .x)
  fromSlot | .inr .reversed => some false | .inl .x => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i|j) k h
    · cases i <;> cases h
      rfl
    · cases j <;> cases h
      rfl

private def treeLink : Link Pair.Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

def block := (assemble.seq (rotateLink.subcall PrivateRowChronologyCm.flush)).seq
  (treeLink.subcall (TreeIO.body program))

@[expose] def input (rs : List Certificate) := bank (Pair.setup [] [] [] [.bit true]) (frames rs) []

@[expose] def output (rs : List Certificate) := bank (TreeIO.state (dictionary rs) false) [] []

def price (rs : List Certificate) :=
  assembleFee rs + 1 + (TreeIO.width (tree rs)+1) + 1 +
    TreeIO.bill program (tree rs) (dictionary rs) false (buildFee rs+8)

theorem exec (rs : List Certificate) : block.Exec (input rs) (output rs) (price rs) := by
  let p := Pair.setup [] [] [] [.bit true]
  let reversed := bank p [] (TreeIO.tape (tree rs)).reverse
  let prepared := bank (TreeIO.state (tree rs) true) [] []
  have first := assembles p rs []
  rw [List.append_nil] at first
  have bulk := (Sweep.identity Tape).invoke assemble_stopped first
    (m := input rs) (s := reversed) (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h)
  have read := rotateLink.subrun (PrivateRowChronologyCm.flush_exec (TreeIO.tape (tree rs)) [])
    (m := reversed) (s := prepared)
    (by intro i; cases i <;> rfl)
    (by
      intro i
      cases i
      · rfl
      · change TreeIO.tape (tree rs) ++ [] = TreeIO.tape (tree rs)
        exact List.append_nil _)
    (by rintro (i|i) h <;> cases i <;> first | rfl | cases h)
  rw [TreeIO.tape_len] at read
  have built := treeLink.subrun (TreeIO.one (counted rs)) (m := prepared) (s := output rs)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|i) h; cases h; cases i <;> rfl)
  exact (bulk.seq read).seq built

private theorem find_valid {valid : ℕ → T → Prop} (rs : List (ReachedTag valid)) {p : ℕ} {witness : T}
    (lookup : find p (records rs) = some witness) : valid p witness := by
  induction rs with
  | nil => cases lookup
  | cons r rs ih =>
    by_cases same : p = r.prime
    · subst p
      simp only [records, List.map_cons, ReachedTag.record, find, ite_true, Option.some.injEq] at lookup
      exact lookup ▸ r.reached
    · apply ih
      simpa only [records, List.map_cons, ReachedTag.record, find, same, ite_false] using lookup

theorem read_sound {valid : ℕ → T → Prop} (rs : List (ReachedTag valid)) {p : ℕ} {witness : T}
    (found : BitYTrie.read (dictionary (records rs)) p = .pair witness .nil) : valid p witness := by
  rw [PrivateCompletionMaskCm.dictionary_read] at found
  apply find_valid rs
  cases hit : find p (records rs) with
  | none => simp [hit] at found
  | some value =>
    rw [hit] at found
    exact congrArg some (by injection found)

abbrev MountTape := PrivateCompletionMaskCm.Tape ⊕ Tape

private def mount : Link Tape MountTape where
  toSlot | .inl .x => some (.inl PrivateCompletionMaskCm.dictionarySlot) | i => some (.inr i)
  fromSlot
    | .inl (.inr (.inl .ctx)) => some (.inl .x)
    | .inr (.inl .x) => none
    | .inr i => some i
    | _ => none
  forward := by
    rintro (i|i) j h <;> cases i <;> cases h <;> rfl
  backward := by
    rintro ((_ | (i|_)) | (j|j)) k h
    · cases h
    · cases i <;> cases h
      rfl
    · cases h
    · cases j <;> cases h <;> rfl
    · cases j <;> cases h <;> rfl

def mounted := mount.subcall block

@[expose] def withDictionary (m : Store PrivateCompletionMaskCm.Tape Cell) (value : List Cell) :
    Store PrivateCompletionMaskCm.Tape Cell
  | .inr (.inl .ctx) => value
  | i => m i

@[expose] def start (m : Store PrivateCompletionMaskCm.Tape Cell) (rs : List Certificate) : Store MountTape Cell :=
  Sum.elim m (input rs)

@[expose] def finish (m : Store PrivateCompletionMaskCm.Tape Cell) (rs : List Certificate) : Store MountTape Cell :=
  Sum.elim (withDictionary m (TreeIO.tape (dictionary rs))) (bank (Pair.setup [] [] [] []) [] [])

theorem installed {valid : ℕ → T → Prop} (m : Store PrivateCompletionMaskCm.Tape Cell)
    (rs : List (ReachedTag valid)) (blank : m PrivateCompletionMaskCm.dictionarySlot = []) :
    mounted.Exec (start m (records rs)) (finish m (records rs)) (price (records rs)) := by
  apply mount.subrun (exec (records rs))
  · rintro (i|i)
    · cases i <;> first | rfl | exact blank.symm
    · cases i <;> rfl
  · rintro (i|i)
    · cases i <;> rfl
    · cases i <;> rfl
  · rintro ((_ | (i|_)) | (j|j)) h
    · rfl
    · cases i <;> first | rfl | cases h
    · rfl
    · cases j <;> first | rfl | cases h
    · cases j <;> cases h

private def maskLink : Link PrivateCompletionMaskCm.Tape MountTape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

@[expose] def unloaded (cap : Store PrivateCompletionMaskCm.Cap Cell) : Store PrivateCompletionMaskCm.Tape Cell :=
  PrivateCompletionMaskCm.bank cap (Walk.bank [] [] [] [] []) []

def installMask := mounted.seq (maskLink.subcall PrivateCompletionMaskCm.block)

/-- Use the trie produced from the actual certified frames as the
resident dictionary for reading the actual capped private ledger. -/
theorem mask_exec {valid : ℕ → T → Prop} (cap : Store PrivateCompletionMaskCm.Cap Cell)
    (rs : List (ReachedTag valid)) (rows : List PrivateCompletionMaskCm.Row)
    (archive : cap (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rows.map FullPrivateParityCm.augmented)).reverse) :
    let certs := records rs
    let endState := Sum.elim (PrivateCompletionMaskCm.output cap certs rows) (bank (Pair.setup [] [] [] []) [] [])
    installMask.Exec (start (unloaded cap) certs) endState (price certs + 1 + PrivateCompletionMaskCm.price rows certs) ∧
      endState (.inl PrivateCompletionMaskCm.maskSlot) = PrivateCompletionMaskCm.mask certs rows := by
  intro certs endState
  have mounted := installed (unloaded cap) rs rfl
  have live : withDictionary (unloaded cap) (TreeIO.tape (dictionary certs)) =
      PrivateCompletionMaskCm.input cap certs := by
    funext i
    rcases i with (_|(i|u))
    · rfl
    · cases i <;> rfl
    · cases u
      rfl
  have run := maskLink.subrun (PrivateCompletionMaskCm.exec cap certs rows archive)
    (m := finish (unloaded cap) certs) (s := endState) (fun i => congrFun live.symm i) (fun _ => rfl)
    (by rintro (_|_) h <;> first | rfl | cases h)
  exact ⟨mounted.seq run, rfl⟩

end PrivateCompletionDictionaryCm

#print axioms PrivateCompletionDictionaryCm.exec
#print axioms PrivateCompletionDictionaryCm.read_sound
#print axioms PrivateCompletionDictionaryCm.installed
#print axioms PrivateCompletionDictionaryCm.mask_exec
