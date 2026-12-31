/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedPublicBlockReadbackCm
public import CofinalClockedTransportCm
public import NumericPrivatePlanLawCm
public import PlannedPrivateEntryCm
import all PrivateStationMountCm
import all PlannedPrivateEntryCm
import all BoundedBatchCm

@[expose] public section

/-! Use the selected raw clocked machine as the post-private reader of
one Boolean plan. A successful read supplies the native winning suffix. -/
noncomputable section
namespace CofinalPublicWinningTailCm

open BitTape BitXCode
open FairStoppedSuffix FairStoppedSuffix.Reader
open KalaiClassLaw (Reduced)
open ReachedPublicBlockReadbackCm (readerAt readback_at)
open NumericPrivatePlanLawCm (PrivateRow)
open AdaptiveClassDraw (Plan)
open scoped Classical

set_option maxRecDepth 35500
set_option maxHeartbeats 6700000

abbrev Checked := CofinalClockedBoundedCm.Checked
abbrev Full (C : Checked) := BoundedBatchCm.Internal C.raw

/-- A cut in the real raw program retains both its PC and every internal
register, including the auxiliary tapes owned by its surrounding scope. -/
structure Landing (C : Checked) where
  pc : C.raw.PC
  store : Store (Full C) Cell

/-- Lift a raw prefix through the left half of a physical sequence.
The saved internal tapes accompany its reached PC. -/
theorem left_landing {I : Type} (P Q : Draw.Block I) {start : Store I Cell}
    {q : P.PC} {out : Store (I⊕P.Aux) Cell} {used : List Bool} {work : ℕ}
    (ran : Draw.Runs P.rule P.start (Block.fill P.Aux start) q out used work) :
    Draw.Runs (P.seq Q).rule (P.seq Q).start (Block.fill (P.seq Q).Aux start) (.inl q)
      ((Block.left (B:=Q.Aux)).put (fun _=>[]) out) used work := by
  let left : Ports (I⊕P.Aux) (I⊕(P.Aux⊕Q.Aux)) := Block.left
  let right : Ports (I⊕Q.Aux) (I⊕(P.Aux⊕Q.Aux)) := Block.right
  have loaded : left.put (fun _=>[]) (Block.fill P.Aux start)=Block.fill (P.seq Q).Aux start := by
    funext i
    rcases i with (_|(_|_)) <;> rfl
  have mounted := Draw.Runs.wire ran left (fun _=>[])
  rw [loaded] at mounted
  exact mounted.front (Draw.wire_stopped left P.stopped) (Draw.wire right Q.rule) Q.start

/-- Lift the private cut through a reached physical subcall. All tapes
outside its injection remain at the original enclosing values. -/
theorem subcall_landing {I J : Type} [Fintype I] (link : Link I J) (P : Draw.Block I)
    (localStart : Store I Cell) (start : Store J Cell) (read : ∀ i,localStart i=link.get start i)
    {q : P.PC} {out : Store (I⊕P.Aux) Cell} {used : List Bool} {work : ℕ}
    (ran : Draw.Runs P.rule P.start (Block.fill P.Aux localStart) q out used work) :
    Draw.Runs (link.drawSub P).rule (link.drawSub P).start
      (Block.fill (link.drawSub P).Aux start) q
      ((link.extend P.Aux).ports.put (Block.fill (link.drawSub P).Aux start) out) used work := by
  let mounted := link.extend P.Aux
  let base := Block.fill (I⊕P.Aux) start
  have loaded : mounted.ports.put base (Block.fill P.Aux localStart)=base := by
    apply mounted.place (m:=start) (b:=start)
    · rintro (p|p)
      · exact read p
      · rfl
    · intro _ _
      rfl
  have step := Draw.Runs.wire ran mounted.ports base
  rw [loaded] at step
  exact step

def factorFlag (out : Store Compact.Stack Cell) : Bool := decide (out .flag=[Cell.bit true])

/-- Read only the real completion flag. Exhausting the time allowance or
failing to reach a winning leaf yields false in the Boolean experiment. -/
def finish (C : Checked) (land : Landing C) (budget : ℕ) : Reader Bool :=
  (readerAt C.raw land.pc land.store budget factorFlag).bind fun observed=>.done (observed.getD false)

def fromRows {N : ℕ} (C : Checked) (budget : ℕ)
    (landing : Reduced N→List PrivateRow→Option (Landing C)) (I : Reduced N) (rows : List PrivateRow) : Reader Bool :=
  (landing I rows).elim (.done false) (fun land=>finish C land budget)

def plan {N : ℕ} (C : Checked) (raw budget : ℕ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (landing : Reduced N→List PrivateRow→Option (Landing C)) : Plan (Reduced N) (raw+1) :=
  NumericPrivatePlanLawCm.plan rh grh N raw (fromRows C budget landing)

/-- The actual bounded reader returned a set public factor flag, with
an exact raw suffix run and its original unread bit tail. -/
theorem winning_suffix (C : Checked) (land : Landing C) (budget : ℕ) {bits tail : List Bool}
    (won : (finish C land budget).read bits=some (true,tail)) :
    ∃ (out : Store (Full C) Cell) (used : List Bool) (work : ℕ),
      bits=used++tail ∧ work≤budget ∧
      Draw.Runs C.raw.rule land.pc land.store C.raw.done out used work ∧ out (.inl .flag)=[Cell.bit true] := by
  rw [finish,Reader.execute_bind] at won
  generalize read : (readerAt C.raw land.pc land.store budget factorFlag).read bits = result at won
  rcases result with (_|⟨(_|flag),rest⟩)
  · cases won
  · cases won
  · change some (flag,rest)=some (true,tail) at won
    obtain ⟨bit,unused⟩ := Prod.mk.inj (Option.some.inj won)
    subst flag
    subst rest
    obtain ⟨out,used,work,cut,fits,ran,flagHit⟩ := readback_at C.raw land.pc land.store budget factorFlag read
    exact ⟨out,used,work,cut,fits,ran,of_decide_eq_true flagHit⟩

variable {f : ℕ→ℕ→ℕ} (clock : ClockCm f)

/-- Mount the existing private decoder on the selected clock's literal
index and budget. The decoder's verified contract is already parametric
in both numerals. -/
theorem clocked_private (q : PrivateArrayQuotaMountCm.Query) (k padding : ℕ) (knobs probe rest : T)
    (literal : clock.index k q.N=BitYBatch.pack
      (EnumeratedScheduleCm.index (PlannedPrivateEntryCm.plan q knobs probe rest) padding) (f k q.N))
    {out : Store PlannedPrivateEntryCm.Tape Cell} {coins : List Bool} {work : ℕ}
    (actual : NumericPrivateEntryCm.block.Exec
      (NumericPrivateEntryCm.start q knobs probe rest (CofinalClockedBoundedCm.input clock q.N k)) out coins work) :
    ∃ paid,PlannedPrivateEntryCm.block.Exec
      (PlannedPrivateEntryCm.clearSaved
        (NumericPrivateEntryCm.start q knobs probe rest (CofinalClockedBoundedCm.input clock q.N k))) out coins paid := by
  let target := NumericPrivateEntryCm.start q knobs probe rest (CofinalClockedBoundedCm.input clock q.N k)
  let selected := PlannedPrivateEntryCm.plan q knobs probe rest
  have layout (i : Compact.Stack) : target (PlannedPrivateEntryCm.compactPort i)=
      Compact.source q.N (BitYBatch.pack (EnumeratedScheduleCm.index selected padding) (f k q.N)) (f k q.N) i := by
    change Compact.source q.N (clock.index k q.N) (f k q.N) i=_
    rw [literal]
  obtain ⟨decodeWork,decoded⟩ := PlannedPrivateEntryCm.prepare_exec q.N selected padding (f k q.N) (f k q.N)
    target layout rfl rfl rfl
  exact ⟨decodeWork+1+work,by simpa only [PlannedPrivateEntryCm.block,List.nil_append] using decoded.draw.seq actual⟩

/-- Keep one private work reserve for the fixed plan and check each
reached native private prefix against it. This leaves the public budget
independent of variations in the realized private running time. -/
theorem replay (C : Checked) (N k : ℕ) (positive : 0<N) (land : Landing C)
    {bits privateCoins publicBits tail : List Bool} {privateWork reserve budget : ℕ}
    (beforePublic : Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux (CofinalClockedBoundedCm.input clock N k))
      land.pc land.store privateCoins privateWork)
    (cut : bits=privateCoins++publicBits) (paid : privateWork≤reserve) (fits : reserve+budget≤f k N)
    (won : (finish C land budget).read publicBits=some (true,tail)) :
    CofinalClockedTransportCm.Replay clock C N k bits := by
  obtain ⟨out,used,work,publicCut,publicFits,suffix,flag⟩ := winning_suffix C land budget won
  have all := beforePublic.trans suffix
  have canonical := C.canonical N (clock.index k N) (f k N) positive _ _ _ all .flag
  have safe : (C.value out).isSome=true := by
    rw [flag] at canonical
    change [Cell.bit true]=[Cell.bit (C.value out).isSome] at canonical
    exact (Cell.bit.inj (List.cons.inj canonical).1).symm
  exact ⟨out,privateCoins++used,tail,privateWork+work,by rw [cut,publicCut,List.append_assoc],
    (Nat.add_le_add paid publicFits).trans fits,safe,all⟩

/-- Executing the terminal Boolean plan asks no classes. On a winning
finite word, it has exactly the reached public reader's outcome and cut. -/
theorem terminal_read {E : Type} {n : ℕ} (cursor : FairCursorLaw.Cursor (Option E)) (r : Reader Bool)
    {bits tail : List Bool}
    (won : AdaptiveClassTape.execute cursor (ReachedPrivatePlan.terminal n r) bits=(true,tail)) :
    r.read bits=some (true,tail) := by
  induction r generalizing bits with
  | done b =>
    change (b,bits)=(true,tail) at won
    obtain ⟨flag,rest⟩ := Prod.mk.inj won
    subst b
    subst bits
    rfl
  | draw l r ihL ihR =>
    cases bits with
    | nil => cases won
    | cons b bits => cases b <;> first | exact ihL won | exact ihR won

/-- The checked numerical class-and-screen trace aligns its winning
Boolean plan with the public suffix. The supplied prefix is the same
private trace mounted at the literal raw cut in the selected driver. -/
theorem scheduled_winner (C : Checked) (N k raw budget reserve : ℕ) (positive : 0<N)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (landing : Reduced N→List PrivateRow→Option (Landing C))
    {I : Reduced N} {caps : MainPrivateScreenScan.Caps} {visits : List (ScheduledPrivateTraceCm.Visit I)}
    {bits afterShared afterPrivate : List Bool}
    (length : visits.length=raw)
    (shared : NumericPrivateDrawCm.cursor rh grh raw N bits=(some I,afterShared))
    (trace : NumericFullPrivateTraceCm.Trace rh grh raw I caps visits afterShared afterPrivate)
    (handoff : ∀ land,landing I (NumericFullPrivateTraceCm.rows visits)=some land →
      ∃ coins work,bits=coins++afterPrivate ∧ work≤reserve ∧
        Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux (CofinalClockedBoundedCm.input clock N k))
          land.pc land.store coins work)
    (fits : reserve+budget≤f k N)
    (won : (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
      (plan C raw budget rh grh landing) bits).1=true) :
    CofinalClockedTransportCm.Replay clock C N k bits := by
  have final := NumericPrivatePlanLawCm.receipt rh grh trace (fromRows C budget landing I) []
  dsimp only at final
  rw [length,List.nil_append] at final
  change (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
    (.ask (fun I=>NumericPrivatePlanLawCm.body rh grh I (fromRows C budget landing I) raw [])) bits).1=true at won
  simp only [AdaptiveClassTape.execute,FairCursorLaw.chain,shared,Option.elim_some] at won
  rw [final] at won
  generalize result : AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
    (ReachedPrivatePlan.terminal 0 (fromRows C budget landing I (NumericFullPrivateTraceCm.rows visits)))
    afterPrivate = report at won
  obtain ⟨formed,tail⟩ := report
  change formed=true at won
  subst formed
  have read := terminal_read (NumericPrivateDrawCm.cursor rh grh raw N)
    (fromRows C budget landing I (NumericFullPrivateTraceCm.rows visits)) result
  cases located : landing I (NumericFullPrivateTraceCm.rows visits) with
  | none => simp [fromRows,located,Reader.read] at read
  | some land =>
    obtain ⟨used,work,cut,paid,rawRun⟩ := handoff land located
    have good : (finish C land budget).read afterPrivate=some (true,tail) := by
      simpa only [fromRows,located,Option.elim_some] using read
    exact replay clock C N k positive land rawRun cut paid fits good

end CofinalPublicWinningTailCm

#print axioms CofinalPublicWinningTailCm.left_landing
#print axioms CofinalPublicWinningTailCm.subcall_landing
#print axioms CofinalPublicWinningTailCm.winning_suffix
#print axioms CofinalPublicWinningTailCm.clocked_private
#print axioms CofinalPublicWinningTailCm.replay
#print axioms CofinalPublicWinningTailCm.scheduled_winner
