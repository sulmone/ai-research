module

public import AddressPoolCm
public import BitYFamilyInvoke
public import BitTapeProbeDriver
import all BitYFamilyInvoke
import all BitTapeProbeDriver

public section

/-! Mount the physical probe family at the field count supplied on
tape, using validated resident proposal and coefficient lookups. -/
noncomputable section
namespace FreshProbeTapeCm

open BitTape BitXCode BitYCost
open BitYFamily (Resident Q Lookups fullPrice)
open BitYProbeCount (reportProgram Correct)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitTape.ScanReader (waiting state)

@[expose] def header (N m A : ℕ) (d p f y : T) : T :=
  .pair (num N) (.pair (num m) (.pair d (.pair p (.pair f (.pair y (num A))))))

private def probeBody : T :=
  let h := T.arg.fst
  let code := BitYFamily.code reportProgram
  .fst (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app code
    h.fst) h.snd.fst) h.snd.snd.fst) h.snd.snd.snd.fst) h.snd.snd.snd.snd.fst) (.literal .nil))
    h.snd.snd.snd.snd.snd.fst) (.literal .nil)) (.literal .nil)) h.snd.snd.snd.snd.snd.snd) T.arg.snd)

def program : T := .pair probeBody .nil
def block := Private.Observe.process program
@[expose] def visit (N m L B H : ℕ) := fullPrice N m L B H + 110

section Family

variable {N m : ℕ} {n : FieldSlot m → ℕ}
  (P : ∀ i, Proposal N (n i)) (F : ∀ i, FieldIncidences.Form (n i + 2))
  (same : ∀ i, F i = (P i).form) (a : FieldSlot m → ProbeNumbers)
  (cert : ∀ i, a i = numbers (P i) (LateUniformProbeFamily.width N))
  (ok : Correct) (A : ℕ)

abbrev reader := RoughProbeFamilyReader.run P NativeLiteralPrimeTest.test ok

variable {d p f y : T} {L K B H U W : ℕ}

theorem probe_call (resident : Resident P F same a cert ok A d p f y L K)
    (fees : ∀ i, BitYProbeCount.fieldPrice N (n i) A (F i) (a i) 220 K ≤ B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i) ≤ H) (bits : List Bool) :
    ∃ out, Call program (.pair (header N m A d p f y) (.bits bits)) out (visit N m L B H) ∧
      RO (RP (RO (Lookups (Q P) (BitYProbeCount.access m + 15))) (RL RB))
        ((reader P ok).read bits) out := by
  let ρ := TreeIO.frame probeBody (.pair (header N m A d p f y) (.bits bits)) .nil
  obtain ⟨out, reached, rep⟩ := BitYFamily.run P F same a cert ok A resident fees source ρ bits
  have input : Within .arg ρ (.pair (header N m A d p f y) (.bits bits)) 2 := Within.arg
  have h := input.left
  have exactRun : Within probeBody ρ out.left (visit N m L B H) := by
    unfold probeBody
    have evaluated := (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app
      (Within.app (Within.app (Within.app (Within.app (Within.app .lam h.left .lam)
        h.right.left .lam) h.right.right.left .lam) h.right.right.right.left .lam)
        h.right.right.right.right.left .lam) .literal .lam)
        h.right.right.right.right.right.left .lam) .literal .lam) .literal .lam)
        h.right.right.right.right.right.right .lam) input.right reached).fst
    exact evaluated.mono (by unfold visit; omega)
  obtain ⟨outcome, bill, rfl, actual, _⟩ := rep
  refine ⟨outcome, Call.body exactRun, ?_⟩
  rw [reader, RoughProbeFamilyReader.run_read, ← BitProbePaidCursor.family_value P F same a cert ok A]
  exact actual


@[expose] def cap (N m L B H : ℕ) := 10 * visit N m L B H + 1

def price (N m A L B H W : ℕ) (d p f y : T) :=
  Private.Observe.work program (TreeIO.width (header N m A d p f y))
    (visit N m L B H) (cap N m L B H) W

def ReplyFits (N m A L B H W : ℕ) (d p f y : T) : Prop :=
  ∀ w : List Bool, w.length ≤ cap N m L B H → ∀ out,
    Call program (.pair (header N m A d p f y) (.bits w)) out (visit N m L B H) →
    TreeIO.width out ≤ W

abbrev Reply (x : Option (∀ i, NativeProbeIdealField.Tuple (P i) (LateUniformProbeFamily.width N)))
    (out : T) :=
  ∃ rest, RO (RP (RO (Lookups (Q P) (BitYProbeCount.access m + 15))) (RL RB)) (some (x, rest)) out

theorem probe_exec (resident : Resident P F same a cert ok A d p f y L K)
    (fees : ∀ i, BitYProbeCount.fieldPrice N (n i) A (F i) (a i) 220 K ≤ B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i) ≤ H)
    (fit : ReplyFits N m A L B H W d p f y)
    {bits tail : List Bool} {x : Option (∀ i, NativeProbeIdealField.Tuple (P i) (LateUniformProbeFamily.width N))}
    (hit : (reader P ok).read bits = some (x, tail)) :
    ∃ used result, bits = used ++ tail ∧ used.length ≤ cap N m L B H ∧
      Reply P x result ∧ block.Exec (waiting (header N m A d p f y) [])
        (state used result false) used (price N m A L B H W d p f y) := by
  have calls (w : List Bool) := probe_call P F same a cert ok A resident fees source w
  have pars : Observe.Parses (reader P ok) probeBody (header N m A d p f y) (visit N m L B H) := by
    intro w
    obtain ⟨out, run, read⟩ := calls w
    refine ⟨out, ?_, ?_⟩
    · obtain ⟨pbody, close, equal, eval⟩ := run
      cases equal
      exact eval
    · cases eq : (reader P ok).read w
      · rw [eq] at read
        exact ⟨fun _ => rfl, fun _ => read⟩
      · rw [eq] at read
        obtain ⟨u, rfl, _⟩ := read
        exact ⟨nofun, nofun⟩
  have ready : Private.Observe.Ready (reader P ok) program (header N m A d p f y)
      (visit N m L B H) (cap N m L B H) W (Reply P) := by
    intro w short
    obtain ⟨out, run, read⟩ := calls w
    refine ⟨out, run, fit w short out run, ?_⟩
    cases eq : (reader P ok).read w with
    | none => rw [eq] at read; exact read
    | some p =>
      obtain ⟨result, t⟩ := p
      rw [eq] at read
      refine ⟨?_, t, read⟩
      obtain ⟨u, rfl, _⟩ := read
      nofun
  obtain ⟨used, split, reached, _⟩ := Observe.trace hit
  have short := Observe.limit pars reached
  obtain ⟨result, rep, run⟩ := Private.Observe.run ready reached short
  exact ⟨used, result, split, short, rep, run⟩

end Family
end FreshProbeTapeCm
#print axioms FreshProbeTapeCm.probe_call
#print axioms FreshProbeTapeCm.probe_exec
