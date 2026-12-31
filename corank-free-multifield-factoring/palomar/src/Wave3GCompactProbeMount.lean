/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCompactProbeBook
public import BitYFlagLookups
import all BitYFlagLookups
public import FreshProbeTapeCm
import all FreshProbeTapeCm

public section

noncomputable section

namespace Wave3GCompactProbeMount

open BitTape BitXCode BitYCost
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open NativeProbeIdealField (count)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitYProbeCount (Correct access)
open BitYFamily (Resident Lookups)
open BitYProbeCount (reportProgram access)
open FreshProbeTapeCm (reader)
open Wave3GCompactProbeBook
open Wave3GFixedPrefix (parser_depth)
open scoped Classical
open private probeBody from FreshProbeTapeCm

set_option maxRecDepth 38000
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 20000

@[expose] def header (N slots A : ℕ) (d p f y : T) :=
  T.pair (FreshProbeTapeCm.header N slots A d p f y) (.pair y (num slots))

private def flatten : T :=
  let raw := T.arg.fst.fst.fst
  let y := T.outer.fst.fst.snd.fst
  let slots := T.outer.fst.fst.snd.snd
  let req := T.mk (.mk (.literal BitTape.Probe.Cache.field) (.mk raw y)) slots
  let result := T.app (.literal (.pair BitTape.Probe.Cache.collect .nil)) req
  .branch .arg (.literal .nil)
    (.branch T.arg.fst.fst (.literal (.pair .nil .nil))
      (.mk (.mk result (.literal .nil)) (.literal .nil)))

private def outer : T :=
  .app (.lam flatten)
    (.app (.literal FreshProbeTapeCm.program) (.mk T.arg.fst.fst T.arg.snd))

def program : T := .pair outer .nil

variable {N slots : ℕ} {n : FieldSlot slots→ℕ}
  (P : ∀ i, Proposal N (n i)) (F : ∀ i, FieldIncidences.Form (n i+2))
  (same : ∀ i,F i=(P i).form) (a : FieldSlot slots→ProbeNumbers)
  (cert : ∀ i,a i=numbers (P i) (LateUniformProbeFamily.width N)) (ok : Correct) (A : ℕ)
variable {d p f y : T} {L K B H : ℕ}

@[expose] def encoded (x : Option (LateUniformProbeFamily.Tuple P)) : T :=
  match x with
  | none => .pair .nil .nil
  | some b => .pair (.pair (packed P b) .nil) .nil

@[expose] def output (v : Option (Option (LateUniformProbeFamily.Tuple P) × List Bool)) : T :=
  v.elim .nil (fun q=>encoded P q.1)

@[expose] def visit (N m L B H : ℕ) :=
  FreshProbeTapeCm.visit N m L B H + collectorPrice N m L + 150

@[expose] def cap (N m L B H : ℕ) := 10*visit N m L B H+1

@[expose] def limitWidth (N m : ℕ) :=
  BitTape.Probe.Cache.space m
    (BitTape.Probe.Cache.span (N.size^8) (8*BitTape.Probe.primeBits N+7))+4

private theorem priced_call (res : Resident P F same a cert ok A d p f y L K)
    (fees : ∀ i, BitYProbeCount.fieldPrice N (n i) A (F i) (a i) 220 K≤B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i)≤H) (bits : List Bool) :
    ∃ raw, Call FreshProbeTapeCm.program
        (.pair (FreshProbeTapeCm.header N slots A d p f y) (.bits bits)) raw
        (FreshProbeTapeCm.visit N slots L B H) ∧
      RO (RP (RO (Lookups (BitYFlag.PricedProbe P) (access slots+15))) (RL RB))
        ((reader P ok).read bits) raw := by
  let ρ := TreeIO.frame probeBody (.pair (FreshProbeTapeCm.header N slots A d p f y) (.bits bits)) .nil
  obtain ⟨out, reached, rep⟩ := BitYFlag.pricedFamily P F same a cert ok A res fees source ρ bits
  have input : Within .arg ρ (.pair (FreshProbeTapeCm.header N slots A d p f y) (.bits bits)) 2 := Within.arg
  have h := input.left
  have exactRun : Within probeBody ρ out.left (FreshProbeTapeCm.visit N slots L B H) := by
    unfold probeBody
    have evaluated := (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app
      (Within.app (Within.app (Within.app (Within.app (Within.app .lam h.left .lam)
        h.right.left .lam) h.right.right.left .lam) h.right.right.right.left .lam)
        h.right.right.right.right.left .lam) .literal .lam)
        h.right.right.right.right.right.left .lam) .literal .lam) .literal .lam)
        h.right.right.right.right.right.right .lam) input.right reached).fst
    exact evaluated.mono (by unfold FreshProbeTapeCm.visit; omega)
  obtain ⟨outcome, bill, rfl, actual, _⟩ := rep
  refine ⟨outcome, Call.body exactRun, ?_⟩
  rw [reader, RoughProbeFamilyReader.run_read, ← BitProbePaidCursor.family_value P F same a cert ok A]
  exact actual

/-- One callback computes the actual probe outcome and serializes its
compact book before the term is placed on the physical output tape. -/
theorem compact_call (res : Resident P F same a cert ok A d p f y L K)
    (fees : ∀ i, BitYProbeCount.fieldPrice N (n i) A (F i) (a i) 220 K≤B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i)≤H)
    (small : ∀ i,count (P i)≤N.size^8) (bits : List Bool) :
    Call program (.pair (header N slots A d p f y) (.bits bits))
      (output P ((reader P ok).read bits)) (visit N slots L B H) := by
  have metadata (i : FieldSlot slots) : ∃ y', Call y (BitYFamily.slot i) y' L ∧
      y'.right.right.right.right.left = num (count (P i)) := by
    obtain ⟨_,_,y',_,_,_,look,hnum,_⟩ := res i
    refine ⟨y',look,?_⟩
    rw [hnum.2.2.2.2.1,cert i,(RoughReachedSetupData.numbers_exact (P i)
      (LateUniformProbeFamily.width N)).2.2.2.2.1]
  obtain ⟨raw,call,related⟩ := priced_call P F same a cert ok A res fees source bits
  let ρ := TreeIO.frame outer (.pair (header N slots A d p f y) (.bits bits)) .nil
  have eval := call.run (Within.literal (ρ:=ρ)) (Within.arg.left.left.mk Within.arg.right)
  apply Call.body
  cases reached : (reader P ok).read bits with
  | none =>
    rw [reached] at related
    change raw = .nil at related
    subst raw
    exact (Within.app Within.lam eval (Within.arg.no Within.literal)).mono (by unfold visit;omega)
  | some ans =>
    obtain ⟨x,last⟩ := ans
    rw [reached] at related
    obtain ⟨_,rfl,body,rest,rfl,data,_⟩ := related
    cases x with
    | none =>
      change body=.nil at data
      subst body
      exact (Within.app Within.lam eval (Within.arg.yes (Within.arg.left.left.no Within.literal))).mono
        (by unfold visit;omega)
    | some x =>
      obtain ⟨book,rfl,present⟩ := data
      let q : T := .pair (.pair (.pair book .nil) rest) .nil
      let ctx := TreeIO.frame flatten q ρ
      have rawProbe : Within .arg ctx q 2 := Within.arg
      have lookup : Within T.arg.fst.fst.fst ctx book 5 := rawProbe.left.left.left
      have outerMeta : Within T.outer.fst.fst.snd.fst ctx y 7 := Within.outer.left.left.right.left
      have outerSlots : Within T.outer.fst.fst.snd.snd ctx (num slots) 7 := Within.outer.left.left.right.right
      have args := ((Within.literal (y:=BitTape.Probe.Cache.field)).mk (lookup.mk outerMeta)).mk outerSlots
      have compact := Within.app (Within.literal (y:=T.pair BitTape.Probe.Cache.collect .nil)) args
        (collect_all P x metadata present small .nil)
      have done : Within flatten ctx (encoded P (some x)) (collectorPrice N slots L+80) := by
        unfold flatten encoded
        exact (rawProbe.yes (rawProbe.left.left.yes
          ((compact.mk Within.literal).mk Within.literal))).mono (by omega)
      exact (Within.app Within.lam eval done).mono (by unfold visit;omega)

theorem output_width (big : 64≤N.size) (degrees : ∀i,2*(n i+2)≤N.size)
    (coeff : ∀i t,((P i).form t).natAbs≤N) (v : Option (Option (LateUniformProbeFamily.Tuple P) × List Bool)) :
    TreeIO.width (output P v)≤limitWidth N slots := by
  rcases v with _|⟨_|x,rest⟩
  · unfold output limitWidth
    simp only [Option.elim_none,TreeIO.nil_width]
    omega
  · unfold output encoded limitWidth
    simp only [Option.elim_some,TreeIO.pair_width,TreeIO.nil_width]
    omega
  · unfold output encoded limitWidth
    simp only [Option.elim_some,TreeIO.pair_width,TreeIO.nil_width]
    have h := packed_width P x big degrees coeff
    omega

end Wave3GCompactProbeMount

#print axioms Wave3GCompactProbeMount.compact_call
#print axioms Wave3GCompactProbeMount.output_width
