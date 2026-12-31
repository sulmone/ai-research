module

public import BitTapeSharpSources
public import CappedPrivateDescendantDemandCm
import all BitTapeSharpSources

public section

/-! Open a high Main rational demand at one resident auxiliary field
using Brown's complete wide source itinerary. Keep its exact response
and the caller's private row number on the same fair stream. -/
noncomputable section
namespace WideAuxSourceCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (state)
open BitTape.Private.Source (outTree Done)
open BitTape.Trial.Auxiliary (runner)
open BitTape.Public (Field coefficient)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open BitTape.Packing.Survey (numbered)
open BitYBackend (Rate)

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

variable {N k : ℕ}

def driverExponent :=
  (BitTape.Private.Source.realize Field.dispatch (runner coefficient ScreenReport.block)).choose

@[expose] def width (k N : ℕ) := BitTape.Public.area ScreenReport.exponent k N

def work (k N : ℕ) :=
  BitTape.Public.fare driverExponent ScreenReport.exponent k N (BitTape.Public.depth k) +
      BitTape.Public.fixed driverExponent ScreenReport.exponent k N

theorem work_rate {k : ℕ} (late : 15≤k) :
    Rate (X:=fun _=>Unit) (LateAuxiliarySchedule.charge k) (fun N _ => work k N) := by
  have read := BitTape.Public.fare_rate (X:=fun _=>Unit) late driverExponent ScreenReport.exponent
    (BitTape.Public.depth k)
  exact read.add ((BitTape.Public.fixed_rate late driverExponent ScreenReport.exponent).widen read.sign)

theorem leaf (f : Field N) (ready : f.Valid k) (p : ℕ) (fits : p.size ≤ BitTape.Public.bound k N) :
    Done Sharp.auxiliary N (width k N) (f.root p) (f.top p) (work k N) := by
  intro bits tail result hit
  exact (BitTape.Private.Source.realize Field.dispatch (runner coefficient ScreenReport.block)).choose_spec
    (by unfold BitTape.Public.area; omega)
    (by unfold BitTape.Public.area; omega)
    (f.root_paid ready ScreenReport.all_exec driverExponent p fits) hit

@[expose] def mount (f : Field N) (occurrence : ℕ) : T :=
  .pair (num occurrence) (f.data (f.S.first::f.S.tail))

@[expose] def input (f : Field N) (occurrence i p : ℕ) : T :=
  .pair (.pair (num i) (num p)) (mount f occurrence)

@[expose] def receipt (occurrence i p : ℕ) (o : Outcome N Word) : T :=
  .pair (.pair (num i) (.pair (num p) (num occurrence))) (outTree o)

private def prepare : T :=
  let key := (T.literal .nil).mk T.arg.snd.snd
  let inf := T.arg.fst.snd.mk (.literal .nil)
  .pair ((key.mk inf).mk (.literal (.bit true))) .nil

private def keep : T :=
  let old := T.arg.snd
  let metadata := old.fst.fst.mk (old.fst.snd.mk old.snd.fst)
  .pair ((metadata.mk T.arg.fst).mk (.literal (.bit false))) .nil

def block := Suspend.step prepare keep Sharp.auxiliary

def price (f : Field N) (occurrence i p : ℕ) (o : Outcome N Word) (sourceWork : ℕ) :=
  Suspend.roundFee prepare keep (input f occurrence i p) (f.root p) (outTree o)
    (receipt occurrence i p o) true false 30 30 sourceWork

theorem run (f : Field N) (ready : f.Valid k) (occurrence i p : ℕ)
    (fits : p.size ≤ BitTape.Public.bound k N)
    {bits tail : List Bool} {o : Outcome N Word} (hit : f.top p bits = some (o,tail)) :
    ∃ used, bits=used++tail ∧
      block.Exec (state (input f occurrence i p) true) (state (receipt occurrence i p o) false)
        used (price f occurrence i p o (work k N)) := by
  have begin : Call prepare (input f occurrence i p) (.pair (f.root p) (.bit true)) 30 := by
    apply Call.body
    exact (((Within.literal.mk Within.arg.right.right).mk
      (Within.arg.left.right.mk Within.literal)).mk Within.literal).mono (by decide)
  have endCall : Call keep (.pair (outTree o) (input f occurrence i p))
      (.pair (receipt occurrence i p o) (.bit false)) 30 := by
    apply Call.body
    have x : Within .arg (.pair (.pair (outTree o) (input f occurrence i p)) keep)
        (.pair (outTree o) (input f occurrence i p)) 2 := .arg
    have metadata := x.right.left.left.mk (x.right.left.right.mk x.right.right.left)
    exact ((metadata.mk x.left).mk Within.literal).mono (by decide)
  obtain ⟨used, suffix, _, ran⟩ := leaf f ready p fits hit
  exact ⟨used,suffix,Suspend.go begin ran endCall⟩

/-- The exact reader law used by the paid controller at its actual
field and parent prime. -/
theorem reader_eq (f : Field N) (ready : f.Valid k) (p : ℕ) (pos : 0<N)
    (hQ : f.Q ∈ FifthIncoming.fieldPrimes (LateAuxiliarySchedule.fieldHeight k N))
    (hr : f.r ∈ FifthIncoming.offsets (LateAuxiliarySchedule.fieldHeight k N)) :
    f.top p = (ReachedAuxiliarySource.source f.rh f.grh k N f.Q f.r p f.F f.bad).read := by
  rw [BitAuxiliarySourceCursor.source_value f.rh f.grh k N f.Q f.r p f.F f.bad hQ hr]
  unfold Field.top
  rw [ready.same]
  exact BitAuxiliaryMountedSource.mounted_value f.rh f.grh k N f.Q f.r p f.F f.bad pos

end WideAuxSourceCm

#print axioms WideAuxSourceCm.run
#print axioms WideAuxSourceCm.reader_eq
