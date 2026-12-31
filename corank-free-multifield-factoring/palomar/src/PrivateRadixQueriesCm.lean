module

public import PrivateCompletionMaskCm
public import BitTapePackEmitRun
public import BitTapeTickets
public import Batteries.Tactic.OpenPrivate
import all PrivateCompletionMaskCm
import all BitTapePackEmitRun
import all BitTapeTickets

public section

/-! Project full reached factor primes into the ordinary numbered
lookup format. Every row ends with its own boundary key. -/
noncomputable section
namespace PrivateRadixQueriesCm

open BitTape BitXCode BitYCost BitTape.Packing
open BitYFeasible (Fast Num Small)
open BitYPrivate (factorsTree listTree)
open BitTape.Packing.Walk (cells)
open PrivateCompletionMaskCm (record)
abbrev PrivateRow := PrivateCompletionMaskCm.Row
open private copyArchive rotateLink walkLink from PrivateCompletionMaskCm

set_option maxRecDepth 31000
set_option maxHeartbeats 850000

@[expose] def primes (r : PrivateRow) := r.factors.map Prod.fst

@[expose] def primeKey (p : ℕ) := 2*p+1
@[expose] def boundaryKey (i : ℕ) := 2*i

@[expose] def rowKeys (i : ℕ) (ps : List ℕ) := ps.map primeKey ++ [boundaryKey i]

@[expose] def keys (rs : List (List ℕ)) (i : ℕ) :=
  (rs.zipIdx i).flatMap (fun r => rowKeys r.2 r.1)

theorem keys_cons (r : List ℕ) (rs : List (List ℕ)) (i : ℕ) :
    keys (r::rs) i = rowKeys i r ++ keys rs (i+1) := by
  rw [keys, List.zipIdx_cons, List.flatMap_cons, keys]

theorem row_boundary (i : ℕ) (ps : List ℕ) :
    (rowKeys i ps).getLast? = some (boundaryKey i) ∧
      (rowKeys i ps).dropLast = ps.map primeKey ∧
      (∀ p ∈ ps, primeKey p % 2 = 1) ∧ boundaryKey i % 2 = 0 := by
  simp [rowKeys, primeKey, boundaryKey]

private def primeBody : T :=
  .branch .arg (.literal .nil) (.mk T.arg.fst.fst (.app .self T.arg.snd))

private theorem prime_counted (fs : SmallPart.Factors) (cap : T) :
    Within primeBody (TreeIO.frame primeBody (factorsTree fs) cap) (listTree num (fs.map Prod.fst))
      (18*fs.length+6) := by
  induction fs with
  | nil => exact (Within.arg.no Within.literal).mono (by decide)
  | cons x xs ih =>
    let env := TreeIO.frame primeBody (factorsTree (x::xs)) cap
    have e : Within .arg env (.pair (BitYPrivate.factorTree x) (factorsTree xs)) 2 := Within.arg
    have more := Within.app Within.self e.right ih
    exact (e.yes (e.left.left.mk more)).mono (by simp only [List.length_cons]; omega)

private def projectionBody : T := .app (.lam primeBody) T.arg.snd.snd.fst.snd
def project : T := .pair projectionBody .nil
@[expose] def projectFee (r : PrivateRow) := 18*r.factors.length+15

theorem projected (r : PrivateRow) :
    Call project (.pair .nil (record r)) (listTree num (primes r)) (projectFee r) := by
  apply Call.body
  let env := TreeIO.frame projectionBody (.pair .nil (record r)) .nil
  have actual : Within T.arg.snd.snd.fst.snd env (factorsTree r.factors) 6 :=
    Within.arg.right.right.left.right
  exact (Within.app Within.lam actual (prime_counted r.factors env)).mono (by unfold projectFee; omega)

abbrev Cap := PrivateCompletionMaskCm.Cap
abbrev SurveyTape := PrivateCompletionMaskCm.Tape
local instance : DecidableEq SurveyTape := Classical.decEq _

def survey := ((copyArchive.seq (rotateLink.subcall PrivateRowChronologyCm.flush)).seq
  (walkLink.subcall (Walk.block (Survey.solver project).code)))

@[expose] def surveyInput (m : Store Cap Cell) :=
  PrivateCompletionMaskCm.bank m (Walk.place [] (Survey.state .nil 0 0) []) []

@[expose] def surveyOutput (m : Store Cap Cell) (rs : List PrivateRow) :=
  PrivateCompletionMaskCm.bank m
    (Walk.place (Survey.records (rs.map primes) 0) (Survey.state .nil rs.length (Survey.largest (rs.map primes))) []) []

def surveyPrice (M : ℕ) (rs : List PrivateRow) :=
  3*(batch record rs).length+4+1+((batch record rs).length+1)+1+
    Walk.price (Survey.solver project).code ((Survey.solver project).fee (Survey.cap M)) rs.length

theorem survey_exec (m : Store Cap Cell) (rs : List PrivateRow) (M : ℕ)
    (stored : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rs.map FullPrivateParityCm.augmented)).reverse)
    (room : 0 < M) (count : rs.length.size ≤ M)
    (fit : ∀ r ∈ rs, TreeIO.width (record r) ≤ M ∧ Survey.wr (primes r) ≤ M ∧ projectFee r ≤ M) :
    survey.Exec (surveyInput m) (surveyOutput m rs) (surveyPrice M rs) := by
  let raw := batch record rs
  let ctx := Survey.state .nil 0 0
  let copied := PrivateCompletionMaskCm.bank m (Walk.place [] ctx []) raw.reverse
  let ordered := PrivateCompletionMaskCm.bank m (Walk.place raw ctx []) []
  have shape : PrivateArchiveCapCm.stream (rs.map FullPrivateParityCm.augmented) = raw := by
    simp only [PrivateArchiveCapCm.stream, PrivateArchiveCapCm.encode, raw, batch, List.flatMap_map, record]
  have pos : m (.inl PrivateArchiveCapMountCm.ledger) = raw.reverse := stored.trans (congrArg List.reverse shape)
  have x := Block.copy_exec (m := surveyInput m) (s := copied) PrivateCompletionMaskCm.archiveSlot
    (.inr (.inr ())) (by nofun) (a := raw.reverse) pos rfl rfl (by
      rintro (i|(i|u)) h
      · rfl
      · rfl
      · cases u
        exact (h rfl).elim)
  rw [List.length_reverse] at x
  have y := rotateLink.subrun (PrivateRowChronologyCm.flush_exec raw []) (m := copied) (s := ordered)
    (by intro i; cases i <;> rfl)
    (by
      intro i
      cases i
      · rfl
      · change raw ++ [] = raw
        exact List.append_nil raw)
    (by
      rintro (_|(i|u)) h
      · rfl
      · cases i <;> first | rfl | cases h
      · cases u
        cases h)
  have surveyedRows := Survey.run (p := project) (ctx := .nil) (M := M) (i := 0) (d := 0) record primes rs
    (show 1 ≤ M from room) (by simpa only [Nat.zero_add] using count) (Nat.zero_le _)
    (fun r h => ⟨(fit r h).1,(fit r h).2.1,projectFee r,(fit r h).2.2,projected r⟩)
  rw [Nat.zero_add, Nat.zero_max] at surveyedRows
  have z := walkLink.subrun surveyedRows.exec (m := ordered) (s := surveyOutput m rs)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|_)) h <;> first | rfl | cases h)
  exact (x.seq y).seq z

private def item (w k : ℕ) := ScaleRun.maskRow (low k w)

private theorem piece {S : Type} {e : S → T} {w u k : S → ℕ} {tail : S → List Cell}
    (hu : Num e w u) (hk : Num e w k) (small : Small w u) (fit : ∀ s, k s < 2^(u s))
    (rest : Fast e w (fun s => cells (tail s))) :
    Fast e w (fun s => cells (item (u s) (k s) ++ tail s)) := by
  have a := Packing.low_fast hk hu small fit
  simpa only [item, ScaleRun.maskRow, List.append_assoc, List.singleton_append] using
    Packing.append (a := fun s => bits (low (k s) (u s))) (by simpa [bits, low] using small)
      a (Packing.cons .last rest)

private structure Job where
  w : ℕ
  i : ℕ
  tags : List ℕ
  idFit : i < 2^w
  wide : Survey.wr tags ≤ w
  keysFit : ∀ k ∈ rowKeys i tags, k < 2^w

private def jobInput (r : Job) := Survey.numbered r.i r.tags
private def jobContext (r : Job) := num r.w
private def jobOutput (r : Job) := Tickets.plain r.w (rowKeys r.i r.tags)

private theorem plainFast : Emits jobInput jobContext Job.w jobOutput jobContext := by
  let e := fun r : Job => T.pair (jobInput r) (jobContext r)
  have a : Fast e Job.w (fun r => Survey.numbered r.i r.tags) := first (q := jobContext) Fast.input
  have w : Num e Job.w Job.w := Num.of_small Small.scale (second (p := jobInput) Fast.input)
  have i : Num e Job.w Job.i :=
    ⟨Small.scale.mono (fun r => Nat.size_le.mpr r.idFit), first a⟩
  let start := fun r : Job => item r.w (boundaryKey r.i)
  let step := fun (r : Job) p tail => item r.w (primeKey p) ++ tail
  have same (r : Job) (ps : List ℕ) : ps.foldr (step r) (start r) = Tickets.plain r.w (rowKeys r.i ps) := by
    induction ps with
    | nil => simp [step, start, rowKeys, item, Tickets.plain]
    | cons p ps ih =>
      rw [List.foldr_cons, ih]
      rfl
  have boundary (r : Job) : boundaryKey r.i < 2^r.w :=
    r.keysFit _ (by simp [rowKeys])
  have base : Fast e Job.w (fun r => cells (start r)) := by
    simpa only [start, boundaryKey, List.append_nil] using
      piece w ((Num.const 2).mul i) Small.scale boundary (tail := fun _ => []) (Fast.const .nil)
  have ps := second a
  simp only [list_eq] at ps
  have len : Small Job.w (fun r => r.tags.length) :=
    Small.scale.mono (fun r => (list_width num r.tags).1.trans r.wide)
  apply Fast.pair _ w.fast
  apply BitYList.equal (x := fun r => cells (r.tags.foldr (step r) (start r))) _
    (fun r => congrArg cells (same r r.tags))
  apply BitYList.fold (step := step) (val := fun _ => cells) (start := start) len ps base
  let h := BitYList.ctx (f := Job.tags) e num (fun _ => cells) step start
  have native : Fast h (fun r : BitYList.Node Job.tags => r.s.w) (fun r => e r.s) := BitYList.original
  have size (r : BitYList.Node Job.tags) : r.x.size ≤ r.s.w :=
    (num_width _).trans (((list_width num r.s.tags).2 r.x (r.mem.subset List.mem_cons_self)).trans r.s.wide)
  have p : Num h (fun r : BitYList.Node Job.tags => r.s.w) (fun r => r.x) :=
    ⟨Small.scale.mono size, BitYList.front⟩
  have fit (r : BitYList.Node Job.tags) : primeKey r.x < 2^r.s.w := by
    apply r.s.keysFit
    exact List.mem_append.mpr (.inl (List.mem_map_of_mem (r.mem.subset List.mem_cons_self)))
  exact piece (w.bind (fun r : BitYList.Node Job.tags => r.s) native) (((Num.const 2).mul p).add (.const 1))
    Small.scale fit BitYList.previous

@[expose] def plainCap (w : ℕ) := 20*(w+1)^2
def plainRoom (w : ℕ) := plainFast.fee (plainCap w)

private theorem plainOne (r : Job) :
    Walk.Step plainFast.code (plainRoom r.w) (jobInput r) (jobContext r) (jobOutput r) (jobContext r) := by
  have sw : r.w.size ≤ r.w := Nat.size_le.mpr Nat.lt_two_pow_self
  have si := Nat.size_le.mpr r.idFit
  have us := Genus.width_num r.w
  have isz := Genus.width_num r.i
  have lw : TreeIO.width (listTree num r.tags) ≤ r.w := r.wide
  have ln := (list_width num r.tags).1.trans r.wide
  have wideEnough : 10*r.w+10 ≤ plainCap r.w := by unfold plainCap; nlinarith
  apply plainFast.step r
  · omega
  · rw [jobInput, Survey.numbered, TreeIO.pair_width]
    omega
  · unfold jobContext; omega
  · unfold jobContext; omega
  · rw [jobOutput, Tickets.plain_len]
    simp only [rowKeys, List.length_append, List.length_map, List.length_singleton]
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right ln 1)).trans (by unfold plainCap; nlinarith)

private theorem plainRuns (w i : ℕ) (rs : List (List ℕ))
    (width : Survey.largest rs ≤ w) (fit : ∀ c ∈ keys rs i, c < 2^w) :
    Walk.Rounds plainFast.code (plainRoom w) (Survey.records rs i) (num w) (Tickets.plain w (keys rs i))
      (num w) rs.length := by
  induction rs generalizing i with
  | nil => exact Walk.Rounds.stop _
  | cons ps rest ih =>
    rw [keys_cons] at fit ⊢
    obtain ⟨headWidth, tailWidth⟩ := max_le_iff.mp width
    have headFit : ∀ c ∈ rowKeys i ps, c < 2^w := fun c hc => fit c (List.mem_append.mpr (.inl hc))
    have boundary := headFit (boundaryKey i) (by simp [rowKeys])
    have idFit : i < 2^w := by unfold boundaryKey at boundary; omega
    let r : Job := ⟨w, i, ps, idFit, headWidth, headFit⟩
    have tail := ih (i := i+1) tailWidth (fun c hc => fit c (List.mem_append.mpr (.inr hc)))
    have replay := Walk.Rounds.step (plainOne r) tail
    simpa only [Survey.records, batch, List.zipIdx_cons, List.flatMap_cons, List.length_cons,
      jobInput, jobContext, jobOutput, r, Tickets.plain, List.flatMap_append] using replay

abbrev Tape := SurveyTape ⊕ (Bool ⊕ Unit)

@[expose] def bank (m : Store SurveyTape Cell) (width count tickets : List Cell) : Store Tape Cell
  | .inl i => m i
  | .inr (.inl false) => width
  | .inr (.inl true) => count
  | .inr (.inr _) => tickets

@[expose] def requestSlot : Tape := .inr (.inr ())
@[expose] def plainSlot : Tape := .inl PrivateCompletionMaskCm.maskSlot

private def surveyLink : Link SurveyTape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def plainLink : Link Walk.Port Tape where
  toSlot
    | .ctx => some (.inr (.inl false))
    | i => some (.inl (.inr (.inl i)))
  fromSlot
    | .inr (.inl false) => some .ctx
    | .inl (.inr (.inl .ctx)) => none
    | .inl (.inr (.inl i)) => some i
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((_ | (p|_)) | (b|_)) i h
    · cases h
    · cases p <;> cases h
      all_goals rfl
    · cases h
    · cases b <;> cases h
      rfl
    · cases h

private def ticketLink : Link Tickets.Stack Tape where
  toSlot
    | .src => some plainSlot
    | .counter => some (.inr (.inl true))
    | .dst => some requestSlot | _ => none
  fromSlot
    | .inl (.inr (.inl .src)) => some .src
    | .inr (.inl true) => some .counter
    | .inr (.inr ()) => some .dst
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((_ | (p|_)) | (b|u)) i h
    · cases h
    · cases p <;> cases h
      rfl
    · cases h
    · cases b <;> cases h
      rfl
    · cases u
      cases h
      rfl

private def flatten := plainLink.subcall (Walk.block plainFast.code)
private def serialize := ticketLink.call Tickets.rule Tickets.start Tickets.done Tickets.stopped

def block := ((surveyLink.subcall survey).seq flatten).seq serialize

@[expose] def start (m : Store Cap Cell) (w : ℕ) :=
  bank (surveyInput m) (TreeIO.tape (num w)) (Tickets.template w) []

private def surveyed (m : Store Cap Cell) (rs : List PrivateRow) (plain : List Cell) :=
  PrivateCompletionMaskCm.bank m (Walk.place plain (Survey.state .nil rs.length (Survey.largest (rs.map primes))) []) []

def output (m : Store Cap Cell) (w : ℕ) (rs : List PrivateRow) :=
  let ids := keys (rs.map primes) 0
  bank (surveyed m rs (Tickets.plain w ids)) (TreeIO.tape (num w)) [] (Lookup.requests w ids.zipIdx)

def price (rs : List PrivateRow) (w M : ℕ) :=
  surveyPrice M rs + 1 + Walk.price plainFast.code (plainRoom w) rs.length +
    1 + Tickets.price w (keys (rs.map primes) 0).length

/-- Keep the original capped archive and emit the physical Lookup
requests. Ticket ordinals follow the full factor order, with a unique
boundary observation at the end of each actual row. -/
theorem exec (m : Store Cap Cell) (rs : List PrivateRow) (w M : ℕ)
    (stored : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rs.map FullPrivateParityCm.augmented)).reverse)
    (room : 0 < M) (count : rs.length.size ≤ M)
    (fit : ∀ r ∈ rs, TreeIO.width (record r) ≤ M ∧ Survey.wr (primes r) ≤ M ∧ projectFee r ≤ M)
    (rowWidth : Survey.largest (rs.map primes) ≤ w)
    (keyFit : ∀ c ∈ keys (rs.map primes) 0, c < 2^w) :
    block.Exec (start m w) (output m w rs) (price rs w M) := by
  let ids := keys (rs.map primes) 0
  let clock := Tickets.template w
  let widthTape := TreeIO.tape (num w)
  let numbered := bank (surveyOutput m rs) widthTape clock []
  let plain := bank (surveyed m rs (Tickets.plain w ids)) widthTape clock []
  have a := surveyLink.subrun (survey_exec m rs M stored room count fit) (m := start m w) (s := numbered)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(b|u)) h; cases h; cases b <;> rfl; cases u; rfl)
  have b := plainLink.subrun (plainRuns w 0 _ rowWidth keyFit).exec (m := numbered) (s := plain)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((_ | (p|u)) | (b|v)) h
      · rfl
      · cases p <;> first | rfl | cases h
      · cases u; rfl
      · cases b <;> rfl
      · cases v; rfl)
  rw [List.length_map] at b
  have c := ticketLink.invoke Tickets.stopped (Tickets.run w ids) (m := plain) (s := output m w rs)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((_ | (p|u)) | (b|v)) h
      · rfl
      · cases p <;> rfl
      · cases u; rfl
      · cases b <;> first | rfl | cases h
      · cases v; cases h)
  exact (a.seq b).seq c

theorem lookup_fit (w : ℕ) (rs : List PrivateRow) (bound : (keys (rs.map primes) 0).length ≤ 2^w)
    (each : ∀ c ∈ keys (rs.map primes) 0, c < 2^w) :
    Lookup.RequestFit w ((keys (rs.map primes) 0).zipIdx) ∧ Lookup.Tickets ((keys (rs.map primes) 0).zipIdx) :=
  ⟨Lookup.zip_fit each bound, Lookup.zip_tickets _ 0⟩

end PrivateRadixQueriesCm

#print axioms PrivateRadixQueriesCm.row_boundary
#print axioms PrivateRadixQueriesCm.survey_exec
#print axioms PrivateRadixQueriesCm.exec
#print axioms PrivateRadixQueriesCm.lookup_fit
