module

public import Wave3FFreshAddress
public import BitTapePrivateObserve
public import BitYAffinePrice
public import BitYSetupRank
import all BitTapePrivateObserve
import all BitYAffinePrice
import all BitYSetupRank

public section

/-! Execute the fresh rational-address reader with a tape-supplied
height. The observer advances only through the reached random prefix. -/
noncomputable section
namespace FreshAddressTapeCm

open BitTape BitXCode BitYCost
open BitTape.Private.Observe (Ready)
open BitTape.ScanReader (state waiting)
open TreeIO (width)
open MainInternalChildLoop (Outcome)
open BitYSetup.Field.Guard (failed factor pass)

@[expose] def reader (N M : ℕ) [NeZero N] :=
  RoughRationalPacketPrefix.reader N M (N.size ^ 3) (N.size ^ 2) NativeLiteralPrimeTest.test

@[expose] def header (N M : ℕ) :=
  T.pair (num N) (.pair (num M) (.pair (num (N.size ^ 3)) (num (N.size ^ 2))))

@[expose] def answer {N : ℕ} (outcome : Outcome N (ℕ × ℕ)) :=
  BitYAffine.encode (some (outcome, []))

@[expose] def cap (N M : ℕ) := PhysicalRationalBits.bitCap M (N.size ^ 3) (N.size ^ 2)

@[expose] def visit (N M : ℕ) := BitYAffine.cost N M + 50

@[expose] def replyWidth (N M : ℕ) := 4 * cap N M + 8 * M.size + 4 * N.size + 50

private def drawBody : T :=
  let h := T.arg.fst
  let test := T.literal (.pair BitYArithmetic.primeCode.right .nil)
  .app (.app (.app (.app (.app (.app (.app
    YPrograms.code.BitNumericalRationalSetup.run h.fst) h.snd.fst) h.snd.snd.fst)
    h.snd.snd.snd) (.literal .nil)) test) T.arg.snd

private def normalize : T :=
  .branch .arg (.literal .nil)
    (.mk (.mk T.arg.fst.fst (.literal (.bits []))) (.literal .nil))

private def body : T := .app (.lam normalize) drawBody

def program : T := .pair body .nil

theorem read_eq (N M : ℕ) [NeZero N] (w : List Bool) :
    (reader N M).read w =
      BitNumericalRationalSetup.run N M (N.size ^ 3) (N.size ^ 2) NativeLiteralPrimeTest.test w := by
  rw [reader, RoughRationalPacketPrefix.read_eq, BitNumericalRationalSetup.run_eq]

private theorem checked_call (N M : ℕ) [NeZero N] (w : List Bool) :
    Call program (.pair (header N M) (.bits w))
      (((reader N M).read w).elim .nil (fun p => answer p.1)) (visit N M) := by
  rw [read_eq]
  apply Call.body
  let ρ := TreeIO.frame body (.pair (header N M) (.bits w)) .nil
  have input : Within .arg ρ (.pair (header N M) (.bits w)) 2 := Within.arg
  have h := input.left
  have got := BitYAffine.prefix_counted (τ := .nil) h.left h.right.left h.right.right.left h.right.right.right
    Within.literal Within.literal input.right
  cases found : BitNumericalRationalSetup.run N M (N.size ^ 3) (N.size ^ 2) NativeLiteralPrimeTest.test w with
  | none =>
    rw [found] at got
    exact (Within.app Within.lam got (Within.arg.no Within.literal)).mono (by unfold visit; omega)
  | some p =>
    obtain ⟨o, tail⟩ := p
    rw [found] at got
    cases o with
    | failed =>
      exact (Within.app Within.lam got (Within.arg.yes
        ((Within.arg.left.left.mk Within.literal).mk Within.literal))).mono (by unfold visit; omega)
    | factor d safe =>
      exact (Within.app Within.lam got (Within.arg.yes
        ((Within.arg.left.left.mk Within.literal).mk Within.literal))).mono (by unfold visit; omega)
    | row address =>
      obtain ⟨Q, r⟩ := address
      exact (Within.app Within.lam got (Within.arg.yes
        ((Within.arg.left.left.mk Within.literal).mk Within.literal))).mono (by unfold visit; omega)

private theorem reply_fits {N M : ℕ} [NeZero N] {w tail : List Bool}
    {o : Outcome N (ℕ × ℕ)} (hit : (reader N M).read w = some (o, tail)) :
    width (answer o) ≤ replyWidth N M := by
  cases o with
  | failed =>
    have h : width (answer (Outcome.failed : Outcome N (ℕ × ℕ))) ≤ 20 := by
      change width (BitYAffine.done failed []) ≤ 20
      decide
    unfold replyWidth
    omega
  | factor d safe =>
    have small := Nat.size_le_size safe.2.1.le
    have digits := Genus.width_num d
    simp only [answer, BitYAffine.encode, BitYAffine.done, factor, TreeIO.pair_width, TreeIO.nil_width]
    have tag : width (.tag 2) ≤ 20 := by decide
    have bits : width (.bits []) = 1 := rfl
    unfold replyWidth
    omega
  | row a =>
    obtain ⟨Q,r⟩ := a
    rw [read_eq] at hit
    have ranks := BitYSetup.Field.ranks hit
    have q := Nat.size_le_size ranks.1
    have rsize := Nat.size_le_size ranks.2
    have digitsQ := Genus.width_num Q
    have digitsR := Genus.width_num r
    simp only [answer, BitYAffine.encode, BitYAffine.done, BitYSetup.Field.Guard.pass, TreeIO.pair_width, TreeIO.nil_width]
    have tag : width (.tag 1) ≤ 20 := by decide
    have bits : width (.bits []) = 1 := rfl
    unfold replyWidth
    omega

theorem ready (N M : ℕ) [NeZero N] :
    Ready (reader N M) program (header N M) (visit N M) (cap N M) (replyWidth N M)
      (fun a y => y = answer a) := by
  intro w _
  have call := checked_call N M w
  cases hit : (reader N M).read w with
  | none =>
    rw [hit] at call
    exact ⟨.nil, call, by simp [replyWidth], rfl⟩
  | some p =>
    obtain ⟨o, tail⟩ := p
    rw [hit] at call
    refine ⟨answer o, call, reply_fits hit, ?_, rfl⟩
    cases o with
    | failed => nofun
    | factor => nofun
    | row a => rcases a with ⟨_, _⟩; nofun

def block := Private.Observe.process program

def price (N M : ℕ) :=
  Private.Observe.work program (width (header N M)) (visit N M) (cap N M) (replyWidth N M)

theorem address_exec {N M : ℕ} [NeZero N] {bits tail : List Bool} {o : Outcome N (ℕ × ℕ)}
    (hit : (reader N M).read bits = some (o, tail)) :
    ∃ used, bits = used ++ tail ∧ used.length ≤ cap N M ∧
      block.Exec (waiting (header N M) []) (state used (answer o) false) used (price N M) := by
  obtain ⟨used, split, exactRead, shortest⟩ := Observe.trace hit
  have len : used.length ≤ cap N M := by
    by_contra! tooLong
    let probe := used.take (cap N M)
    have initial := List.take_prefix (cap N M) used
    have exactLength : probe.length = cap N M := by simp [probe, Nat.min_eq_left tooLong.le]
    have rejected := shortest probe initial (exactLength ▸ tooLong)
    obtain ⟨result, suffix, full⟩ := RoughRationalPacketPrefix.run_total N M (N.size ^ 3)
      (N.size ^ 2) NativeLiteralPrimeTest.test probe (by exact exactLength.ge)
    rw [reader, RoughRationalPacketPrefix.read_eq, full] at rejected
    contradiction
  obtain ⟨output, rfl, physical⟩ := Private.Observe.run (ready N M) exactRead len
  exact ⟨used, split, len, physical⟩

end FreshAddressTapeCm

#print axioms FreshAddressTapeCm.address_exec
