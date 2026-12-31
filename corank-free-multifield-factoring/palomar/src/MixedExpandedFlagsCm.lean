/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainExpandedFlagsCm
public import PairedBandParityBaseCm
public import MixedProbeBooksCm
public import Batteries.Tactic.OpenPrivate
import all MainExpandedFlagsCm

public section

/-! Route each signed atom by its original disjoint ordinal. Main and
wide read the actual mixed book. Narrow reads the exact corrected
archive at its ordinal, retaining its marked algebraic incidence. -/
noncomputable section
namespace MixedExpandedFlagsCm

open BitTape BitXCode BitYCost
open TreeIO (frame state)
open ExpandedSignedSplitCm (SignedAtom signedAtomTree)
open PhysicalSignedPeelingCm (Row StampedAtom)
open Wave3GCRTParityLabels (Column code)
open SparseParityRuns (Entry)
open BitYPrivate (listTree)
open private append_flags from MainExpandedFlagsCm

set_option maxRecDepth 27000
set_option maxHeartbeats 4900000

structure Resident where
  mixed : MainExpandedFlagsCm.Resident
  base : ℕ
  wideBase : ℕ
  archive : List CorrectedPrivateSurveyCm.Public

@[expose] def Resident.tree (c : Resident) :=
  T.pair (.pair (num c.base) (num c.wideBase))
    (.pair (PairedArchiveParityOrdinalCm.table 0 c.archive) c.mixed.tree)

structure Narrow (c : Resident) (a : SignedAtom) where
  request : Wave3GCRTParityRow.Request
  bound : ℕ
  fit : ∀ e∈Wave3GCRTParityRow.entries request, (code e.1).size≤bound
  slot : ℕ
  attached : a.1.ordinal=c.base+slot
  belowWide : a.1.ordinal<c.wideBase
  archived : c.archive[slot]?=some (.archive request bound fit)
  field : a.1.field=request.archive.field
  canonical : 2≤a.1.field
  atom : a.1.atom=Wave3GCRTArchiveCorrection.atom request.archive

@[expose] def Narrow.flags {c : Resident} {a : SignedAtom} (r : Narrow c a) :=
  PairedArchiveParityOrdinalCm.flags (PairedBandParityBaseCm.localAtom c.base a) r.request

def routeFee (c : Resident) (a : SignedAtom) :=
  85*(c.base.size+c.wideBase.size+a.1.ordinal.size+1)

def oneFee (c : Resident) (a : SignedAtom) (cpu out : ℕ) :=
  routeFee c a + cpu + 22*out + 100

inductive Trace (c : Resident) : List SignedAtom → List (Entry Column) → ℕ → Prop
  | done : Trace c [] [] 8
  | main {a rest out spent} (before : a.1.ordinal<c.base) (field : a.1.field=0)
      (reached : MainExpandedFlagsCm.Mounted c.mixed a) (tail : Trace c rest out spent) :
      Trace c (a::rest) (MainExpandedAtomParityCm.flags reached.input++out)
        (spent+oneFee c a (c.mixed.cost+MainExpandedAtomParityCm.steps reached.input)
          (MainExpandedAtomParityCm.flags reached.input).length)
  | wide {a rest out spent} (after : c.base≤a.1.ordinal) (later : c.wideBase≤a.1.ordinal)
      (field : a.1.field=1) (reached : MainExpandedFlagsCm.Mounted c.mixed a) (tail : Trace c rest out spent) :
      Trace c (a::rest) (MainExpandedAtomParityCm.flags reached.input++out)
        (spent+oneFee c a (c.mixed.cost+MainExpandedAtomParityCm.steps reached.input)
          (MainExpandedAtomParityCm.flags reached.input).length)
  | narrow {a rest out spent} (reached : Narrow c a) (tail : Trace c rest out spent) :
      Trace c (a::rest) (reached.flags++out)
        (spent+oneFee c a (PairedBandParityBaseCm.fee c.base a) reached.flags.length)

private def signed : T := T.arg.fst
private def ordinal := signed.fst.snd.fst
private def earlier := T.app (T.app ltCode ordinal) T.outer.fst.fst
private def narrowRange := T.app (T.app ltCode ordinal) T.outer.fst.snd
private def direct : T :=
  let resident := T.outer.snd.snd
  let n := T.app resident.snd signed.fst.fst
  let data := signed.mk (resident.fst.mk n)
  (T.app (.literal MainExpandedAtomParityCm.program) data).fst.snd

private def narrow : T :=
  let data := T.outer.fst.fst.mk (signed.mk T.outer.snd.fst)
  (T.app (.literal PairedBandParityBaseCm.program) data).fst.snd

private def route : T := .branch earlier (.branch narrowRange direct narrow) direct

private def loop : T :=
  .branch .arg (.literal .nil)
    (.app (.lam BitYSparseMount.appendBody) (route.mk (T.app .self T.arg.snd)))

private def env (c : Resident) (as : List SignedAtom) := frame loop (listTree signedAtomTree as) c.tree

private theorem tests (c : Resident) (a : SignedAtom) (rest : List SignedAtom) :
    Within earlier (env c (a::rest)) (.bit (decide (a.1.ordinal<c.base))) (38*c.base.size+60) ∧
    Within narrowRange (env c (a::rest)) (.bit (decide (a.1.ordinal<c.wideBase))) (38*c.wideBase.size+60) := by
  have x : Within .arg (env c (a::rest)) (listTree signedAtomTree (a::rest)) 2 := .arg
  have cfg : Within .outer (env c (a::rest)) c.tree 3 := .outer
  have idx : Within ordinal (env c (a::rest)) (num a.1.ordinal) 6 := x.left.left.right.left
  exact ⟨(BitYPre.lt_apply idx cfg.left.left).mono (by have := min_le_right a.1.ordinal.size c.base.size; omega),
    (BitYPre.lt_apply idx cfg.left.right).mono (by have := min_le_right a.1.ordinal.size c.wideBase.size; omega)⟩

private theorem readDirect {c : Resident} {a : SignedAtom} (rest : List SignedAtom)
    (ready : MainExpandedFlagsCm.Mounted c.mixed a) :
    Within direct (env c (a::rest)) (BitYFlag.pack code (MainExpandedAtomParityCm.flags ready.input))
      (c.mixed.cost+MainExpandedAtomParityCm.steps ready.input+30) := by
  have x : Within .arg (env c (a::rest)) (listTree signedAtomTree (a::rest)) 2 := .arg
  have cfg : Within .outer (env c (a::rest)) c.tree 3 := .outer
  have count := ready.count.run cfg.right.right.right x.left.left.left
  have book := cfg.right.right.left
  rw [ready.book] at book
  have out := (MainExpandedAtomParityCm.counted ready.input).run Within.literal (x.left.mk (book.mk count))
  exact out.left.right.mono (by omega)

private theorem readNarrow {c : Resident} {a : SignedAtom} (rest : List SignedAtom) (ready : Narrow c a) :
    Within narrow (env c (a::rest)) (BitYFlag.pack code ready.flags) (PairedBandParityBaseCm.fee c.base a+25) := by
  have x : Within .arg (env c (a::rest)) (listTree signedAtomTree (a::rest)) 2 := .arg
  have cfg : Within .outer (env c (a::rest)) c.tree 3 := .outer
  have called := (PairedBandParityBaseCm.counted c.base ready.slot a c.archive ready.request ready.bound
    ready.fit ready.attached ready.archived).run Within.literal (cfg.left.left.mk (x.left.mk cfg.right.left))
  exact called.left.right.mono (by omega)

private theorem walked {c : Resident} {as : List SignedAtom} {es : List (Entry Column)} {n : ℕ}
    (reached : Trace c as es n) : Within loop (env c as) (BitYFlag.pack code es) n := by
  induction reached with
  | done => exact (Within.arg.no Within.literal).mono (by decide)
  | @main a rest out spent before field ready tail ih =>
    obtain ⟨test,_⟩ := tests c a rest
    rw [decide_eq_true before] at test
    have atHead := test.yes (a:=T.branch narrowRange direct narrow) (readDirect rest ready)
    have input : Within .arg (env c (a::rest)) (listTree signedAtomTree (a::rest)) 2 := .arg
    have joined := Within.app Within.lam (atHead.mk (Within.app Within.self input.right ih))
      (append_flags (MainExpandedAtomParityCm.flags ready.input) out (env c (a::rest)))
    exact (input.yes joined).mono (by unfold oneFee routeFee; omega)
  | @wide a rest out spent after later field ready tail ih =>
    obtain ⟨low,high⟩ := tests c a rest
    rw [decide_eq_false (not_lt_of_ge after)] at low
    rw [decide_eq_false (not_lt_of_ge later)] at high
    have atHead := low.no (b:=direct) (high.no (b:=narrow) (readDirect rest ready))
    have input : Within .arg (env c (a::rest)) (listTree signedAtomTree (a::rest)) 2 := .arg
    have joined := Within.app Within.lam (atHead.mk (Within.app Within.self input.right ih))
      (append_flags (MainExpandedAtomParityCm.flags ready.input) out (env c (a::rest)))
    exact (input.yes joined).mono (by unfold oneFee routeFee; omega)
  | @narrow a rest out spent ready tail ih =>
    obtain ⟨low,high⟩ := tests c a rest
    have above : ¬ a.1.ordinal<c.base := by have := ready.attached; omega
    rw [decide_eq_false above] at low
    rw [decide_eq_true ready.belowWide] at high
    have atHead := low.no (b:=direct) (high.yes (a:=direct) (readNarrow rest ready))
    have input : Within .arg (env c (a::rest)) (listTree signedAtomTree (a::rest)) 2 := .arg
    have joined := Within.app Within.lam (atHead.mk (Within.app Within.self input.right ih))
      (append_flags ready.flags out (env c (a::rest)))
    exact (input.yes joined).mono (by unfold oneFee routeFee; omega)

@[expose] def input (c : Resident) (r : Row StampedAtom) (original : T) (retained : Bool) :=
  T.pair c.tree (.pair (.pair (.bit retained) original) (ExpandedSignedSplitCm.output r))

private def body : T :=
  let info := T.arg.snd.fst
  let split := T.arg.snd.snd
  let flags := T.app ((T.literal loop).mk T.arg.fst) split.snd.snd
  (info.mk (split.mk flags)).mk (.literal (.bit true))

def program : T := .pair body .nil
def block := TreeIO.body program

theorem counted (c : Resident) (r : Row StampedAtom) (original : T) (retained : Bool)
    {es : List (Entry Column)} {work : ℕ} (trace : Trace c (ExpandedSignedSplitCm.atomPart r.entries) es work) :
    Call program (input c r original retained)
      (.pair (ExpandedSignedParityCm.frameInput r original retained (MainExpandedFlagsCm.terms es)) (.bit true))
      (work+30) := by
  apply Call.body
  let ρ := frame body (input c r original retained) .nil
  have x : Within .arg ρ (input c r original retained) 2 := .arg
  have actual := Within.app (Within.literal.mk x.left) x.right.right.right.right (walked trace)
  have packed : BitYFlag.pack code es = BitYFlag.pack id (MainExpandedFlagsCm.terms es) := by
    simp [BitYFlag.pack, MainExpandedFlagsCm.terms, Function.comp_def]
  rw [packed] at actual
  exact ((x.right.left.mk (x.right.right.mk actual)).mk Within.literal).mono (by omega)

end MixedExpandedFlagsCm

#print axioms MixedExpandedFlagsCm.counted
