/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RelaxedReturnedColumnsCm
public import WideDirectContextBlockCm
public import WideReachedQueueArchiveCm
public import Batteries.Tactic.OpenPrivate
public import AuxiliaryReturnedIdealParity
import all AuxiliaryReturnedIdealParity
import all RelaxedTerminalParityCm

@[expose] public section

/-! The reached auxiliary tree cancels the algebraic slope columns above
its mounted floor. The rational report cutoff does not enter the cancellation. -/
noncomputable section
namespace WideDirectReturnedColumnsCm

open BitTape BitXCode
open MainInternalChildLoop (Outcome ordered)
open MainInternalRequestLoop (Word Atom)
open MainInternalRecognizedSearch (ledgerExponent)
open MainWordIdealParity (atom word cancelChildren)
open FifthSourceIncidence (pointSlope)
open FifthChildRationalPopulation (rawBox)
open AuxiliaryExecutedFrame (Mode restoreHead)
open AuxiliaryReturnedIdealParity (boundary)
open BitTape.Trial.Auxiliary (task inside)
open BitTape.Trial (got)
open BitYPublic.Floor.Rank (decoded chosen)
open BitYSource.Rank (Job)
open BitAuxiliaryNumberSchedule (Frame)
open ReachedAuxiliarySource (inPrimeInterval interval_iff)
open RelaxedDispatchCm (Mount)
open RelaxedTerminalParityCm (Geometry)
open WideDirectCoefficientCm (Ready)
open WideReachedQueueBookCm (Book reader outcome book_read)
open WideReachedQueueArchiveCm (Item items)
open RelaxedTerminalReaderCm (rootReader root_eq)
open FairStoppedSuffix FairStoppedSuffix.Reader
open private slope_boundary child_boundary word_cons marked_atom expected from RelaxedTerminalParityCm
open RelaxedAnchorWitnessCm (frame_trace ChildRows)
open SmallFactorStreamedTrials (ret)

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 8100000

variable {N W : ℕ} {c : Mount N}

private theorem point_in_box (sized : c.field.Bound W) (geometry : Geometry c)
    {R : Frame} {rows : List Frame} {m : Mode} (active : c.field.Active R) (prime : m.prime.Prime)
    (i : ℕ) (good : got (c.job R m rows) i = true) :
    (task (c.job R m rows) (inside m) i).v ∈ rawBox m.prime c.field.S.height R.width
      c.field.Q c.field.r (LateAuxiliaryFloorRank.residue c.field.Q c.field.r m) := by
  let req := c.job R m rows
  have has := ((Bool.and_eq_true _ _).mp good).1
  cases reached : (decoded (req.job i).p).1 with
  | none =>
    change (decoded (req.job i).p).1.isSome = true at has
    simp [reached] at has
  | some v =>
    let slope := LateAuxiliaryFloorRank.residue c.field.Q c.field.r m
    have decodedEq := req.decode_eq i
    change (decoded (req.job i).p).1 =
      PhysicalStripRank.decode m.prime c.field.S.height R.width c.field.Q c.field.r slope.val i at decodedEq
    have value : (req.job i).v = v := by
      unfold Job.v chosen
      rw [reached]
      rfl
    rw [reached] at decodedEq
    unfold PhysicalStripRank.decode at decodedEq
    split at decodedEq
    · rename_i populated
      have fits := PhysicalStripRank.stripFits (sized.big R active)
      rw [PhysicalStripRank.fullCount slope prime.pos geometry.fieldPrime geometry.offset fits] at populated
      change (req.job i).v ∈ _
      rw [value, Option.some.inj decodedEq]
      exact PhysicalStripRank.pointMem slope prime.pos geometry.fieldPrime geometry.offset fits populated
    · cases decodedEq

private theorem descent_parity (sized : c.field.Bound W) (geometry : Geometry c)
    {p : ℕ} (prime : p.Prime) (above : c.field.S.base < p) (bad : ¬ (p : ℤ) ∣ c.field.bad)
    (s : ZMod p) (depth : ℕ) :
    ∀ (rows : List Frame), rows.length ≤ depth → (∀ R ∈ rows, c.field.Active R) →
      ∀ m : Mode, m.prime.Prime → ∀ (coins tail : List Bool) (result : Word),
      c.descend m rows coins = some (.row result, tail) → word result p s = expected m p s := by
  induction depth with
  | zero =>
    intro rows small _ m _ coins tail result hit
    have empty : rows = [] := List.length_eq_zero_iff.mp (by omega)
    subst rows
    rw [Mount.descend] at hit
    cases hit
  | succ depth ih =>
    intro rows small active m parent coins tail result hit
    cases rows with
    | nil =>
      rw [Mount.descend] at hit
      cases hit
    | cons R rows =>
      obtain ⟨i, rat, alg, children, gotRank, _, _, _, shape, trace⟩ := frame_trace hit
      let v := (task (c.job R m rows) (inside m) i).v
      have actual := point_in_box sized geometry (active R List.mem_cons_self) parent i gotRank
      change v ∈ _ at actual
      change ChildRows (fun q => c.children rows q (pointSlope q v))
        (ordered c.field.S.base c.field.bad alg) children at trace
      have childrenParity :
          List.Forall₂ (fun q W => word W p s = if q = p ∧ pointSlope p v = s then 1 else 0)
            (ordered c.field.S.base c.field.bad alg) children := by
        refine List.Forall₂.imp ?_ trace
        intro q child reached
        obtain ⟨childTape, unread, returned⟩ := reached
        change c.children rows q (pointSlope q v) childTape = some (.row child, unread) at returned
        by_cases live : inPrimeInterval c.field.S.base c.field.S.first.child q = true
        · have childPrime := ((interval_iff c.field.rh c.field.grh _ _ _).mp live).1
          unfold Mount.children at returned
          rw [ite_eq_left live] at returned
          have suffix := BitTape.Public.suffix q rows
          have room := suffix.length_le.trans (show rows.length ≤ depth by simpa using small)
          have later : ∀ R' ∈ BitTape.Public.lookup q rows, c.field.Active R' :=
            fun R' mem => active R' (List.mem_cons_of_mem _ (suffix.subset mem))
          have parity := ih _ room later (.internal q (pointSlope q v)) childPrime _ _ child returned
          exact parity.trans (child_boundary q p v s prime)
        · unfold Mount.children at returned
          rw [ite_eq_right live] at returned
          cases returned
      have cancel := cancelChildren c.field.S.base p c.field.bad v alg s above bad children childrenParity
      change result = restoreHead m (⟨m.prime, v, rat, alg⟩ :: children.flatten) at shape
      rw [shape]
      cases m with
      | source q =>
        change word (⟨q, v, (q, 1) :: rat, alg⟩ :: children.flatten) p s = 0
        rw [word_cons]
        exact cancel
      | internal q slope =>
        change word (⟨q, v, rat, (q, 1) :: alg⟩ :: children.flatten) p s = boundary q slope p s
        rw [word_cons, marked_atom, add_assoc, cancel, add_zero]
        exact slope_boundary actual prime s

/-- The full returned word's algebraic incidence is zero above the
recursive floor, at each good prime and each individual slope. -/
theorem root_zero (sized : c.field.Bound W) (geometry : Geometry c)
    {p q : ℕ} (prime : p.Prime) (above : c.field.S.base < p) (bad : ¬ (p : ℤ) ∣ c.field.bad)
    (s : ZMod p) {coins tail : List Bool} {result : Word}
    (hit : c.top q coins = some (.row result, tail)) :
    word result p s = 0 := by
  unfold Mount.top at hit
  by_cases live : inPrimeInterval c.field.S.base c.field.S.first.parent q = true
  · rw [ite_eq_left live] at hit
    have rootPrime := ((interval_iff c.field.rh c.field.grh _ _ _).mp live).1
    exact descent_parity sized geometry prime above bad s _ (c.field.S.first :: c.field.S.tail)
      le_rfl (fun _ mem => mem) (.source q) rootPrime _ _ result hit
  · simp [live, ret] at hit

theorem root_columns (ready : Ready c W) (geometry : Geometry c)
    {p q : ℕ} (prime : p.Prime) (above : c.field.S.base<p) (good : ¬(p : ℤ) ∣ c.field.bad)
    (leading : c.field.F (Fin.last c.field.d) ∣ c.field.bad)
    {coins tail : List Bool} {result : Word} (hit : c.top q coins=some (.row result,tail)) :
    (∀ s : ZMod p,FifthSourcePublicRow.publicColumn c.field.F result p s=0) ∧
    (result.map (fun a=>((FieldIncidences.norm c.field.F a.point).factorization p : ZMod 2))).sum=0 := by
  have known : ∀ a∈result,MainReturnedNormFactors.ValidNorm c.field.F a :=
    fun a mem=>(RelaxedReturnedColumnsCm.root_verified hit a mem).1
  exact FifthSourcePublicRow.columnsOfReturned c.field.F result c.field.bad prime good leading known
    (fun s=>(FifthSourcePublicRow.numericalColumn_eq c.field.F result p s known).trans
      (root_zero ready.sized geometry prime above good s hit))

theorem mounted_geometry (r : WideAuxNumericScheduleCm.Rates) (x : WideReachedContextCodecCm.Input)
    (fieldPrime : x.row.leaf.Q∈FifthIncoming.fieldPrimes x.row.height)
    (offset : x.row.leaf.r∈FifthIncoming.offsets x.row.height) :
    Geometry (WideDirectContextBlockCm.mounted r x) := ⟨fieldPrime,offset⟩

theorem mounted_leading (r : WideAuxNumericScheduleCm.Rates) (x : WideReachedContextCodecCm.Input) :
    let c := WideDirectContextBlockCm.mounted r x
    c.field.F (Fin.last c.field.d) ∣ c.field.bad := by
  change x.row.leaf.field (Fin.last (x.row.n+2)) ∣ WideReachedResidentRowCm.bad x.row
  unfold WideReachedResidentRowCm.bad BitIntegerProbeCursor.numbers
  dsimp only
  exact dvd_mul_right _ _

/-- Each exported item retains the source reader receipt at its
own scheduled prime. -/
theorem item_read (ps : List ℕ) (field i : ℕ) {coins tail : List Bool} {outs : List (Outcome N Word)}
    (read : (reader c ps).read coins=some (outs,tail)) :
    ∀ x∈items field i ps outs,∃ bits left,c.top x.prime bits=some (x.reply,left) := by
  induction ps generalizing i coins tail outs with
  | nil=>intro x mem; cases mem
  | cons p ps ih=>
    rw [reader,Reader.execute_bind] at read
    cases first : (rootReader c p).read coins with
    | none=>simp [first] at read
    | some pair=>
      obtain ⟨o,left⟩ := pair
      simp only [first,SmallFactorStreamedTrials.read_map] at read
      unfold SmallFactorStreamedTrials.transform SmallFactorStreamedTrials.thenRead SmallFactorStreamedTrials.ret at read
      cases rest : (reader c ps).read left with
      | none=>simp [rest] at read
      | some pair=>
        obtain ⟨os,remaining⟩ := pair
        rw [rest] at read
        have eq : o::os=outs := congrArg Prod.fst (Option.some.inj read)
        subst outs
        intro x mem
        change x∈⟨field,i,p,o⟩::items field (i+1) ps os at mem
        rcases List.mem_cons.mp mem with rfl|later
        · exact ⟨coins,left,by simpa only [root_eq] using first⟩
        · exact ih (i+1) rest x later

theorem exported (ready : Ready c W) (geometry : Geometry c)
    (leading : c.field.F (Fin.last c.field.d) ∣ c.field.bad) (ps : List ℕ) (b : Book c ps) (field i : ℕ)
    {x : Item N} (written : x∈items field i ps (outcome c ps b))
    {result : Word} (accepted : x.reply=.row result) :
    (∀ a∈result,MainReturnedNormFactors.ValidNorm c.field.F a) ∧
      (∀ p : ℕ,p.Prime → c.field.S.base<p → ¬(p:ℤ)∣c.field.bad → ∀ s : ZMod p,word result p s=0) ∧
      (∀ p : ℕ,p.Prime → c.field.S.base<p → ¬(p:ℤ)∣c.field.bad →
        (∀ s : ZMod p,FifthSourcePublicRow.publicColumn c.field.F result p s=0) ∧
        (result.map (fun a=>((FieldIncidences.norm c.field.F a.point).factorization p : ZMod 2))).sum=0) := by
  obtain ⟨_,read⟩ := book_read c ps b
  obtain ⟨bits,left,hit⟩ := item_read ps field i read x written
  rw [accepted] at hit
  exact ⟨fun a mem=>(RelaxedReturnedColumnsCm.root_verified hit a mem).1,
    fun _ prime above good s=>root_zero ready.sized geometry prime above good s hit,
    fun _ prime above good=>root_columns ready geometry prime above good leading hit⟩

end WideDirectReturnedColumnsCm

#print axioms WideDirectReturnedColumnsCm.root_zero
#print axioms WideDirectReturnedColumnsCm.mounted_leading
#print axioms WideDirectReturnedColumnsCm.exported
