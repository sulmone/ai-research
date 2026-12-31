/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3FReaderFair
public import BitTapePrivateObserve
public import BitTapeOrderControl
import all BitTapePrivateObserve
import all BitTapeOrderControl

public section

noncomputable section

namespace Wave3GFixedPrefix

open BitTape MeasureTheory
open BitTape.ScanReader (state waiting)
open BitTape.Private.Observe (Ready fee query stateAt)
open FairStoppedSuffix.Reader
open BitZFair (law cut readPrefix)
open BitXCode (T)
open scoped Classical

set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

/-- Every finite reader attains its largest consumed prefix length. -/
theorem deepest {α : Type} (r : FairStoppedSuffix.Reader α) :
    ∃ w a, w.length=r.depth ∧ r.read w=some (a,[]) := by
  induction r with
  | done a => exact ⟨[],a,rfl,rfl⟩
  | draw l r il ir =>
    rcases le_total l.depth r.depth with below|above
    · obtain ⟨w,a,len,ret⟩ := ir
      exact ⟨true::w,a,by simp [depth,len,max_eq_right below],ret⟩
    · obtain ⟨w,a,len,ret⟩ := il
      exact ⟨false::w,a,by simp [depth,len,max_eq_left above],ret⟩

/-- The observer's existing cap suffices for a single prefetched word. -/
theorem parser_depth {α : Type} {r : FairStoppedSuffix.Reader α} {p h : T} {c : ℕ}
    (parses : Observe.Parses r p h c) : r.depth ≤ 10*c+1 := by
  obtain ⟨w,a,len,read⟩ := deepest r
  exact len ▸ Observe.limit parses read

@[expose] def event {α : Type} (b : ℕ) (r : FairStoppedSuffix.Reader α) (bad : α → Bool) : Set Stream :=
  {w | ((r.read (readPrefix b w)).map (fun a => bad a.1)).getD false = true}

/-- Padding the prefix to a fixed cap preserves the exact stopped reader
payoff. The implementation may discard the unused suffix of this cap. -/
theorem fixed_probability {α : Type} (b : ℕ) (r : FairStoppedSuffix.Reader α) (bad : α→Bool)
    (enough : r.depth≤b) : law.real (event b r bad) = r.mean (fun a => if bad a then 1 else 0) := by
  rw [BitTape.Epoch.law_word b _ (fun xs => ((r.read xs).map (fun a => bad a.1)).getD false) (fun _ => Iff.rfl)]
  have h := uniform_suffix r b 0 enough (fun a _ => if bad a then (1:ℝ) else 0)
  simp only [Nat.add_zero,uniform] at h
  convert h using 1
  apply congrArg (uniform b)
  funext xs
  cases r.read xs <;> simp

theorem suffix_fresh {α : Type} (b : ℕ) (r : FairStoppedSuffix.Reader α) (bad : α → Bool)
    {S : Set Stream} (measurable : MeasurableSet S) :
    law.real (event b r bad ∩ Fair.drop b ⁻¹' S) = law.real (event b r bad)*law.real S := by
  apply Fair.Determined.independent _ measurable
  intro w v same hw
  have agree : BitZFair.cut b w = BitZFair.cut b v := funext (fun i => same i.val i.isLt)
  have words : readPrefix b w = readPrefix b v := congrArg List.ofFn agree
  change ((r.read (readPrefix b v)).map (fun a => bad a.1)).getD false = true
  rw [←words]
  exact hw

abbrev Tape := Pair.Port ⊕ Unit

@[expose] def bank (s : Store Pair.Port Cell) (n : ℕ) : Store Tape Cell
  | .inl i => s i
  | .inr _ => Arena.tally n

private def portLink : Link Pair.Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (j|j) i h
    · cases h
      rfl
    · cases h

private def pop := Order.Control.one (fun (_ : View Tape Cell) i =>
  match i with | .inl _ => .stay | .inr _ => .pop)

def lap := (portLink.drawSub Offer.block).seq pop.draw

theorem lap_exec (h : T) (w : List Bool) (b : Bool) (n : ℕ) :
    lap.Exec (bank (waiting h w) (n+1)) (bank (waiting h (w++[b])) n) [b] 8 := by
  have push : Offer.block.Exec (waiting h w) (waiting h (w++[b])) [b] 6 := by
    unfold waiting state ScanReader.buffer
    rw [List.reverse_append]
    exact Offer.exec h w.reverse b
  have lifted := portLink.drawRun push
    (m:=bank (waiting h w) (n+1)) (s:=bank (waiting h (w++[b])) (n+1))
    (fun _ => rfl) (fun _ => rfl)
    (by
      rintro (j|j) e
      · cases e
      · rfl)
  have drop : pop.Exec (bank (waiting h (w++[b])) (n+1)) (bank (waiting h (w++[b])) n) 1 := by
    apply Order.Control.exec
    rintro (j|j)
    · rfl
    · rfl
  simpa only [lap,List.append_nil] using lifted.seq drop.draw

private theorem word_travel (h : T) (w coins : List Bool) :
    lap.Travel (.inr ()) (bank (waiting h w) coins.length) (bank (waiting h (w++coins)) 0)
      coins (coins.length*10) := by
  induction coins generalizing w with
  | nil =>
    simp only [List.length_nil,List.append_nil,Nat.zero_mul]
    exact Draw.Runs.refl _ _
  | cons b coins ih =>
    have one := lap_exec h w b coins.length
    have armed : bank (waiting h w) (coins.length+1) (.inr ()) ≠ [] := by
      simp [bank,Arena.tally]
    have both := (one.travel (i:=.inr ()) armed).trans (ih (w++[b]))
    have terms : (w++[b])++coins = w++(b::coins) := by simp
    rw [terms] at both
    have budget : 8+2+coins.length*10 = (b::coins).length*10 := by
      simp only [List.length_cons,Nat.succ_mul]
      omega
    rw [budget] at both
    exact both

def program (p : T) :=
  (lap.again (.inr ())).seq ((portLink.subcall (query p)).draw)

@[expose] def work (p h : T) (c cap W : ℕ) := cap*10+2+fee p (TreeIO.width h) c cap W

/-- Read the whole fixed word through the linear draw loop and run one
counted callback. The callback's returned spare bits are not reused. -/
theorem mounted {α : Type} {r : FairStoppedSuffix.Reader α} {p h : T}
    {c cap W : ℕ} {R : α → T → Prop} (ready : Ready r p h c cap W R)
    (enough : r.depth≤cap) (w : Stream) :
    ∃ a y t,
      r.read (readPrefix cap w)=some (a,t) ∧ R a y ∧
      (program p).Exec (bank (waiting h []) cap)
        (bank (state (readPrefix cap w) y false) 0) (readPrefix cap w) (work p h c cap W) ∧
      Draw.Covers w 0 (readPrefix cap w) := by
  let word := readPrefix cap w
  have len : word.length=cap := List.length_ofFn
  obtain ⟨a,t,read⟩ := Wave3FReaderFair.ready r word (by rwa [len])
  obtain ⟨y,call,size,answer⟩ := ready word len.le
  rw [read] at answer
  have queryRun := BitTape.Private.Observe.call_exec word len.le call size
  have exact : stateAt h word y = state word y false := by
    cases y <;> first | rfl | exact (answer.1 rfl).elim
  rw [exact] at queryRun
  have physical := portLink.subrun queryRun
    (m:=bank (waiting h word) 0) (s:=bank (state word y false) 0)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (j|j) e
      · cases e
      · rfl)
  have all := word_travel h [] word
  rw [List.nil_append,len] at all
  have pref := all.exit (by rfl)
  have both := pref.seq physical.draw
  rw [List.append_nil] at both
  exact ⟨a,y,t,read,answer.2,both.mono (by unfold work; omega),
    (Fair.covers_ofFn w 0 (cut cap w)).mpr (by funext i; simp [cut,Fair.drop])⟩

open BitYBackend (Rate Cost)

/-- A single cubic call pays for the physical callback. Its exponent is
three times the bound on the header, visit count, prefix and reply size. -/
theorem work_rate {X : ℕ → Type} {a : ℝ} {head : ∀ N, X N → T}
    {c cap W : Cost X} (p : T)
    (hh : Rate a (fun N x => TreeIO.width (head N x)))
    (hc : Rate a c) (hp : Rate a cap) (hw : Rate a W) :
    Rate (3*a) (fun N x => work p (head N x) (c N x) (cap N x) (W N x)) := by
  have cn (n : ℕ) := Rate.c (X:=X) n
  have ca (n : ℕ) := (cn n).widen hh.sign
  have r : Rate a (fun N x => BitTape.Private.Observe.room
      (TreeIO.width (head N x)) (c N x) (cap N x) (W N x)) :=
    (((((cn 80).left ((((cn 4).left hp).add hh).add (ca 2))).add
      ((cn 40).left hw)).add hc).add ((cn 24).left hp)).add (ca 130)
  have cubed : Rate (3*a) (fun N x => fee p
      (TreeIO.width (head N x)) (c N x) (cap N x) (W N x)) := by
    rw [show 3*a=a+(a+a) by ring]
    exact TreeIO.cubic_rate (BitTape.Private.Observe.code p) r
  exact (((hp.right (cn 10)).add (ca 2)).widen (by linarith only [hh.sign])).add cubed

end Wave3GFixedPrefix

#print axioms Wave3GFixedPrefix.parser_depth
#print axioms Wave3GFixedPrefix.fixed_probability
#print axioms Wave3GFixedPrefix.suffix_fresh
#print axioms Wave3GFixedPrefix.mounted

#print axioms Wave3GFixedPrefix.work_rate
