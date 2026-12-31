/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateDrawCm
public import BitTapePrivateClass
public import Batteries.Tactic.OpenPrivate
import all BitTapePrivateClass
import all BitTapePrivateClassCheck

@[expose] public section

/-! The stopped physical class reader retains the runtime raw horizon. -/
noncomputable section
namespace NumericPrivateClassCm

open BitTape BitXCode BitYCost Filter
open BitTape.Private
open NumericPrivateDrawCm (cursor limits)
open BitTape.Pair (Port)
open BitTape.ScanReader (waiting state)
open BitTape.Private.Class (ceiling padding returned width_returned)
open private trim_none trim_reject trim_accept from BitTapePrivateClassCheck
open KalaiClassLaw (Reduced)
open FairStoppedSuffix (Reader)
open FairCursorLaw (fits)
open TreeIO (frame width)

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def header (raw N : ℕ) := Sentinel.header (NumericPrivateDrawCm.header raw N) (padding N)
def horizon (raw N : ℕ) := BoundedClassWord.horizon (KalaiOuterAcceptance.scale N) (limits raw N)

abbrev code := BitTape.Private.Class.code
abbrev body := BitTape.Private.Class.body
abbrev trim := BitTape.Private.Class.trim
abbrev block := BitTape.Private.Class.block

def input (raw N : ℕ) := waiting (header raw N) []
abbrev output := @BitTape.Private.Class.output

theorem reader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) :
    ∃ r : Reader (Option (Reduced N)), fits r (cursor rh grh k N) := by
  obtain ⟨r,h,_⟩ := NativeClassProposal.native rh grh N (limits k N)
  exact ⟨FairFiniteRetry.retry r (limits k N).outer,FairFiniteRetry.native h (limits k N).outer⟩

theorem consumed {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {k N : ℕ}
    {r : Reader (Option (Reduced N))} (f : fits r (cursor rh grh k N)) {w : List Bool} {a : Option (Reduced N)}
    (hit : r.read w=some (a,[])) : w.length≤horizon k N := by
  obtain ⟨B,agree⟩ := f
  let pad := List.replicate (B+horizon k N) false
  have room : B≤(w++pad).length := by simp [pad]; omega
  have localRoom : horizon k N≤(w++pad).length := by simp [pad]; omega
  have seen : r.read (w++pad)=some (a,pad) := BoundedNativeWord.read_append r w [] a hit pad
  have same := Option.some.inj ((agree (w++pad) room).symm.trans seen)
  have w' := ((BoundedClassWord.actual rh grh N (limits k N)) (w++pad) localRoom).1
  change (w++pad).length≤(cursor rh grh k N (w++pad)).2.length+horizon k N at w'
  rw [same,List.length_append] at w'
  dsimp only at w'
  omega

def bill (k N len : ℕ) := Sentinel.bill (NumericPrivateDrawCm.visits k N) len (BitXUncut.margin N)+50

theorem check {k N : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {r : Reader (Option (Reduced N))} (odd : Odd N) (same : fits r (cursor rh grh k N)) (w : List Bool) :
    Call code (.pair (header k N) (.bits w)) (match r.read w with
      | none => .nil | some a => returned a.1) (bill k N w.length) := by
  let e := frame body (.pair (header k N) (.bits w)) .nil
  let pad := padding N
  let work := cursor rh grh k N (w++pad)
  obtain ⟨v,hit,x,eq,rel⟩ := NumericPrivateDrawCm.counted (k:=k) odd rh grh (w++pad)
  change v=.pair x (.bits work.2) at eq
  subst v
  have trial := (Sentinel.run (w:=w) (pad:=pad) hit).run
    (Within.literal (ρ:=e)) Within.arg
  have safety := BitXUncut.Blocks.class_safe rh grh N (limits k N)
  have agreement := BitXCursor.of_fits same
  have exactRead := congrFun (BitXUncut.sentinel_exact safety agreement) w
  change BitXUncut.stripMargin (BitXUncut.margin N) (some work)=r.read w at exactRead
  have length : pad.length=BitXUncut.margin N := List.length_replicate
  rw [←length] at exactRead
  by_cases room : pad.length≤work.2.length
  · rw [Sentinel.admitted,ite_eq_left room] at trial
    rw [show BitXUncut.stripMargin pad.length (some work)=
      some (work.1,work.2.take (work.2.length-pad.length)) by simp [BitXUncut.stripMargin,room]] at exactRead
    rw [←exactRead]
    rcases rel with ⟨nil,rfl⟩|⟨t,z,seen,rfl,hr⟩
    · change work.1=none at nil
      rw [nil]
      exact Call.body ((Within.app Within.lam trial (trim_reject e)).mono (by unfold bill; rw [length];omega))
    · change work.1=some t at seen
      rw [seen]
      exact Call.body ((Within.app Within.lam trial (trim_accept t hr e)).mono (by unfold bill; rw [length];omega))
  · rw [Sentinel.admitted,ite_eq_right room] at trial
    rw [show BitXUncut.stripMargin pad.length (some work)=none by simp [BitXUncut.stripMargin,room]] at exactRead
    rw [←exactRead]
    exact Call.body ((Within.app Within.lam trial (trim_none e)).mono (by unfold bill; rw [length];omega))

def price (k N : ℕ) := Observe.work code (width (header k N)) (bill k N (horizon k N))
  (horizon k N) (ceiling N)+horizon k N+3

theorem ready {k N : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {r : Reader (Option (Reduced N))} (odd : Odd N) (same : fits r (cursor rh grh k N)) :
    Observe.Ready r code (header k N) (bill k N (horizon k N)) (horizon k N) (ceiling N) (fun a t=>t=returned a) := by
  intro w len
  have h := check odd same w
  have hm : bill k N w.length≤bill k N (horizon k N) := by unfold bill Sentinel.bill; omega
  cases e : r.read w with
  | none =>
    rw [e] at h
    exact ⟨_,h.mono hm,by unfold ceiling; rw [TreeIO.nil_width]; omega,rfl⟩
  | some pair =>
    rw [e] at h
    refine ⟨_,h.mono hm,width_returned pair.1,?_,rfl⟩
    cases pair with
    | mk a tail =>
      cases a <;> simp [returned]

theorem exec_stopped {k N : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {r : Reader (Option (Reduced N))} (odd : Odd N) (same : fits r (cursor rh grh k N))
    {w : List Bool} {a : Option (Reduced N)} (hit : r.read w=some (a,[])) :
    block.Exec (input k N) (output a) w (price k N) := by
  have len := consumed same hit
  obtain ⟨t,rfl,p⟩ := Observe.run (ready odd same) hit len
  have clear : (Block.clear Port.arg).Exec (state w (returned a) false) (output a)
      ((bits w.reverse).length+2) := by
    apply Block.clear_exec _ rfl rfl
    intro i e
    cases i <;> first | rfl | exact (e rfl).elim
  have path := p.seq clear.draw
  rw [List.append_nil] at path
  refine path.mono ?_
  unfold price
  simp only [Verify.bits_length,List.length_reverse]
  omega

theorem exec {k N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (odd : Odd N) {w tail : List Bool} {a : Option (Reduced N)}
    (margin : BitXUncut.margin N≤tail.length) (hit : cursor rh grh k N w=(a,tail)) :
    ∃ used, w=used++tail ∧ block.Exec (input k N) (output a) used (price k N) := by
  obtain ⟨r,fit⟩ := reader rh grh k N
  have e := (BitXUncut.guarded_iff (BitXUncut.Blocks.class_safe rh grh N (limits k N))
    (BitXCursor.of_fits fit) margin).mp (congrArg some hit)
  obtain ⟨u,eq,ret,_⟩ := BitTape.Observe.trace e
  exact ⟨u,eq,exec_stopped odd fit ret⟩


end NumericPrivateClassCm

#print axioms NumericPrivateClassCm.exec
