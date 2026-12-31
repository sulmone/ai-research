/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivatePlanLawCm
public import NumericPrivateClassCm
public import LiteralIntervalRetry
public import PrivatePlanInputCm
public import Batteries.Tactic.OpenPrivate
import all LiteralIntervalRetry
import all NumericFullPrivateTraceCm

@[expose] public section

/-! Extract the actual chronological private visits from an accepted
numerical plan word, with the concrete margin required by the sampler. -/
noncomputable section
namespace NumericPrivateExtractionCm

open BitTape KalaiClassLaw AdaptiveClassDraw
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open MainPrivateScreenReports (State initial)
open MainPrivateScreenScan (zeroCounts)
open NumericPrivatePlanLawCm (body plan screen PrivateRow)
open NumericFullPrivateTraceCm (Trace rows)
open ScheduledPrivateTraceCm (Visit)
open private rows_cons from NumericFullPrivateTraceCm
open scoped Classical

set_option maxRecDepth 32000
set_option maxHeartbeats 6300000

def screenDepth (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ} (K : Reduced N) : ℕ :=
  (ConfigurablePrivateScreenReaderCm.reader rh grh N (List.ofFn (TenScreenNumericCm.window N))
    (initial K.a K.positive)).depth

def screenBits (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) : ℕ :=
  (Finset.univ : Finset (Reduced N)).sup (screenDepth rh grh)

abbrev drawBits := NumericPrivateClassCm.horizon

def bodyBits (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N raw remaining : ℕ) : ℕ :=
  BitXUncut.margin N + remaining * (drawBits raw N + screenBits rh grh N)

def inputBits (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N raw : ℕ) : ℕ :=
  drawBits raw N + bodyBits rh grh N raw raw

def parityWidth {a : ℕ} : Option (State a) → ℕ
  | none => 0
  | some s => (TenScreenPrivateParityCm.entries s.factors).toFinset.sup (fun entry => entry.1.code.size)

theorem parity_fits {a : ℕ} (response : Option (State a)) :
    ∀ s, response = some s → ∀ entry ∈ TenScreenPrivateParityCm.entries s.factors,
      entry.1.code.size ≤ parityWidth response := by
  intro s rfl entry member
  exact Finset.le_sup (f := fun e => e.1.code.size) (List.mem_toFinset.mpr member)

def Fixed {N : ℕ} {I : Reduced N} (vs : List (Visit I)) : Prop :=
  ∀ v ∈ vs, v.remaining = 0 ∧ v.launched = 0 ∧ v.counts = zeroCounts

theorem endpoint_screen (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N : ℕ} (large : 4 ≤ N) {I J : Reduced N} {r : PrivateChronological.Row N}
    (picked : BitTape.Private.Endpoint.result I J = .accepted r) :
    r.endpoint.a ≤ N ∧ ∃ p : 0 < r.endpoint.a, (screen rh grh r p).depth ≤ screenBits rh grh N := by
  obtain ⟨K,eq⟩ := BitTape.Private.Endpoint.endpoint I J (by omega) picked
  have a : r.endpoint.a = K.a := congrArg PrivateCanonicalProduct.PairCode.a eq
  have fits : K.a ≤ N := by
    by_contra! h
    have size : K.a^2 ≤ 4*N := K.leading_square_bound
    nlinarith only [size,Nat.mul_le_mul large (Nat.le_refl N),Nat.mul_self_lt_mul_self h]
  have width (u : ℕ) (p : 0 < u) (same : u = K.a) :
      (ConfigurablePrivateScreenReaderCm.reader rh grh N (List.ofFn (TenScreenNumericCm.window N))
        (initial u p)).depth ≤ screenBits rh grh N := by
    subst u
    exact Finset.le_sup (s := Finset.univ) (f := screenDepth rh grh) (Finset.mem_univ K)
  have positive : 0 < r.endpoint.a := a.symm ▸ K.positive
  exact ⟨a.symm ▸ fits, positive, width _ positive a⟩

theorem draw_keeps (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N raw : ℕ}
    {bits tail : List Bool} {reply : Option (Reduced N)}
    (room : drawBits raw N ≤ bits.length)
    (draw : NumericPrivateDrawCm.cursor rh grh raw N bits = (reply, tail)) :
    bits.length ≤ tail.length + drawBits raw N := by
  have bound := (BoundedClassWord.actual rh grh N (NumericPrivateDrawCm.limits raw N) bits room).1
  change bits.length ≤ (NumericPrivateDrawCm.cursor rh grh raw N bits).2.length + drawBits raw N at bound
  rw [draw] at bound
  exact bound

theorem native_read (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N raw : ℕ}
    {bits tail : List Bool} {reply : Option (Reduced N)} (margin : BitXUncut.margin N ≤ tail.length)
    (draw : NumericPrivateDrawCm.cursor rh grh raw N bits = (reply, tail)) :
    ∃ reader : Reader (Option (Reduced N)), fits reader (NumericPrivateDrawCm.cursor rh grh raw N) ∧
      reader.read bits = some (reply, tail) := by
  obtain ⟨reader,agrees⟩ := NumericPrivateClassCm.reader rh grh raw N
  have read := (BitXUncut.guarded_iff (BitXUncut.Blocks.class_safe rh grh N (NumericPrivateDrawCm.limits raw N))
    (BitXCursor.of_fits agrees) margin).mp (congrArg some draw)
  exact ⟨reader,agrees,read⟩

private theorem public_inverse {α β : Type} {k : ℕ} (cursor : Cursor (Option α))
    (t : Reader β) (next : β → Plan α k) {bits tail : List Bool}
    (hit : AdaptiveClassTape.execute cursor (ReachedPrivatePlan.publicRead t next) bits = (true, tail)) :
    ∃ out after, t.read bits = some (out, after) ∧
      AdaptiveClassTape.execute cursor (next out) after = (true, tail) := by
  induction t generalizing bits with
  | done out => exact ⟨out,bits,rfl,hit⟩
  | draw l r ihL ihR =>
    cases bits with
    | nil => simp [ReachedPrivatePlan.publicRead,AdaptiveClassTape.execute] at hit
    | cons b bits =>
      cases b
      · obtain ⟨out,after,seen,solved⟩ := ihL (bits := bits) hit
        exact ⟨out,after,seen,solved⟩
      · obtain ⟨out,after,seen,solved⟩ := ihR (bits := bits) hit
        exact ⟨out,after,seen,solved⟩

inductive Accepted {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (raw : ℕ) (I : Reduced N) (finish : List PrivateRow → Reader Bool)
    (old : List PrivateRow) (remaining : ℕ) (bits tail : List Bool) : Prop
  | completed (vs : List (Visit I)) (after : List Bool) (length : vs.length = remaining)
      (fixed : Fixed vs) (trace : Trace rh grh raw I PrivatePlanInputCm.caps vs bits after)
      (read : (finish (old ++ rows vs)).read after = some (true, tail))
  | factor (vs : List (Visit I)) (beforeFactor : List Bool) (length : vs.length < remaining)
      (fixed : Fixed vs) (trace : Trace rh grh raw I PrivatePlanInputCm.caps vs bits beforeFactor)
      (J : Reduced N) (d : ℕ)
      (draw : NumericPrivateDrawCm.cursor rh grh raw N beforeFactor = (some J, tail))
      (hit : BitTape.Private.Endpoint.result I J = .factor d) (safe : BitXHeap.Safe N d)
      (margin : BitXUncut.margin N ≤ tail.length)

theorem body_extract (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N raw : ℕ} (large : 4 ≤ N) (I : Reduced N) (finish : List PrivateRow → Reader Bool) :
    ∀ (remaining : ℕ) (old : List PrivateRow) {bits tail : List Bool},
      bodyBits rh grh N raw remaining ≤ bits.length →
      AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
        (body rh grh I finish remaining old) bits = (true, tail) →
      Accepted rh grh raw I finish old remaining bits tail := by
  intro remaining
  induction remaining with
  | zero =>
    intro old bits tail _ hit
    obtain ⟨out,after,read,stop⟩ := public_inverse (k := 0) (NumericPrivateDrawCm.cursor rh grh raw N)
      (finish old) AdaptiveClassDraw.Plan.stop hit
    have pair : (out,after) = (true,tail) := stop
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    exact .completed [] bits rfl (by simp [Fixed]) (.done bits) (by simpa [rows,ScheduledPrivateTraceCm.kept] using read)
  | succ remaining ih =>
    intro old bits tail room hit
    have bill : BitXUncut.margin N + (remaining + 1) * (drawBits raw N + screenBits rh grh N) ≤
        bits.length := room
    rw [Nat.succ_mul] at bill
    have enough : drawBits raw N ≤ bits.length := by omega
    cases drawn : NumericPrivateDrawCm.cursor rh grh raw N bits with
    | mk reply middle =>
      cases reply with
      | none => simp [body,AdaptiveClassTape.execute,FairCursorLaw.chain,drawn,FairCursorLaw.pureValue] at hit
      | some J =>
        have took := draw_keeps rh grh enough drawn
        have margin : BitXUncut.margin N ≤ middle.length := by omega
        cases endpoint : BitTape.Private.Endpoint.result I J with
        | factor d =>
          have seen : (decide (BitXHeap.Safe N d),middle) = (true,tail) := by
            simpa only [body,AdaptiveClassTape.execute,FairCursorLaw.chain,drawn,Option.elim_some,
              endpoint,FairCursorLaw.pureValue] using hit
          have safe : BitXHeap.Safe N d := of_decide_eq_true (congrArg Prod.fst seen)
          have eq : middle = tail := congrArg Prod.snd seen
          cases eq
          exact .factor [] bits (Nat.succ_pos remaining) (by simp [Fixed]) (.done bits) J d drawn endpoint safe margin
        | accepted row =>
          obtain ⟨fits,positive,width⟩ := endpoint_screen rh grh large endpoint
          let next : Option (State row.endpoint.a) → Plan (Reduced N) remaining :=
            fun response => body rh grh I finish remaining (old ++ (response.map (ScheduledFullPrivateSlotCm.row row)).toList)
          have solve : AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
              (ReachedPrivatePlan.publicRead (screen rh grh row positive) next) middle = (true,tail) := by
            simpa only [body,AdaptiveClassTape.execute,FairCursorLaw.chain,drawn,Option.elim_some,
              endpoint,dite_eq_left positive,next] using hit
          obtain ⟨response,after,screened,rest⟩ := public_inverse _ _ _ solve
          have price := LiteralIntervalRetry.consumed _ _ _ _ screened
          have afterRoom : bodyBits rh grh N raw remaining ≤ after.length := by
            unfold bodyBits
            omega
          have report : ConfigurablePrivateScreensCm.scan rh grh N (List.ofFn (TenScreenNumericCm.window N))
              (initial row.endpoint.a positive) middle = some (response,after) := by
            simpa only [screen,ConfigurablePrivateScreenReaderCm.scan_eq] using screened
          let v : Visit I := ⟨0,0,zeroCounts,J,row,endpoint,positive,fits,response,parityWidth response,parity_fits response⟩
          have eligible : v.counts.rows < PrivatePlanInputCm.caps.rows := by
            change zeroCounts.rows < PrivatePlanInputCm.caps.rows
            decide
          have getFixed (vs : List (Visit I)) (fixed : Fixed vs) : Fixed (v :: vs) := by
            intro u member
            rcases List.mem_cons.mp member with rfl | mem
            · exact ⟨rfl,rfl,rfl⟩
            · exact fixed _ mem
          cases ih (old ++ (response.map (ScheduledFullPrivateSlotCm.row row)).toList) afterRoom rest with
          | completed vs last length fixed trace read =>
            have now : Trace rh grh raw I PrivatePlanInputCm.caps (v :: vs) bits last :=
              .step eligible margin drawn report trace
            refine .completed (v :: vs) last (by simp only [List.length_cons,length]) (getFixed vs fixed) now ?_
            simpa only [rows_cons,List.append_assoc,NumericFullPrivateTraceCm.kept,v] using read
          | factor vs beforeFactor length fixed trace K d sampled got safe finalMargin =>
            have now : Trace rh grh raw I PrivatePlanInputCm.caps (v :: vs) bits beforeFactor :=
              .step eligible margin drawn report trace
            exact .factor (v :: vs) beforeFactor (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using length)
              (getFixed vs fixed) now K d sampled got safe finalMargin

theorem plan_extract (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N raw : ℕ} (large : 4 ≤ N) (finish : Reduced N → List PrivateRow → Reader Bool)
    {bits tail : List Bool} (room : inputBits rh grh N raw ≤ bits.length)
    (hit : AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
      (plan rh grh N raw finish) bits = (true, tail)) :
    ∃ (I : Reduced N) (after : List Bool),
      NumericPrivateDrawCm.cursor rh grh raw N bits = (some I, after) ∧
      BitXUncut.margin N ≤ after.length ∧
      Accepted rh grh raw I (finish I) [] raw after tail := by
  unfold inputBits at room
  have enough : drawBits raw N ≤ bits.length := by omega
  cases drawn : NumericPrivateDrawCm.cursor rh grh raw N bits with
  | mk reply after =>
    cases reply with
    | none => simp [plan,AdaptiveClassTape.execute,FairCursorLaw.chain,drawn,FairCursorLaw.pureValue] at hit
    | some I =>
      have took := draw_keeps rh grh enough drawn
      have bodyRoom : bodyBits rh grh N raw raw ≤ after.length := by omega
      have margin : BitXUncut.margin N ≤ after.length := by unfold bodyBits at bodyRoom; omega
      have solved : AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
          (body rh grh I (finish I) raw []) after = (true,tail) := by
        simpa only [plan,AdaptiveClassTape.execute,FairCursorLaw.chain,drawn,Option.elim_some] using hit
      exact ⟨I,after,rfl,margin,body_extract rh grh large I (finish I) raw [] bodyRoom solved⟩

theorem accepted_word (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N raw : ℕ} (large : 4 ≤ N) (finish : Reduced N → List PrivateRow → Reader Bool)
    {bits : List Bool} (room : inputBits rh grh N raw ≤ bits.length)
    (won : (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
      (plan rh grh N raw finish) bits).1 = true) :
    let tail := (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
      (plan rh grh N raw finish) bits).2
    ∃ (I : Reduced N) (after : List Bool),
      NumericPrivateDrawCm.cursor rh grh raw N bits = (some I, after) ∧
      BitXUncut.margin N ≤ after.length ∧
      Accepted rh grh raw I (finish I) [] raw after tail := by
  intro tail
  apply plan_extract rh grh large finish room
  exact Prod.ext won rfl

end NumericPrivateExtractionCm

#print axioms NumericPrivateExtractionCm.native_read
#print axioms NumericPrivateExtractionCm.body_extract
#print axioms NumericPrivateExtractionCm.plan_extract
#print axioms NumericPrivateExtractionCm.accepted_word
