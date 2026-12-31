module

public import ScheduledPrivateTraceCm
import all ScheduledPrivateTraceCm

@[expose] public section

/-! Constrain the supplied raw frames to the identical boot frame
emitted from the installed arithmetic horizon. -/
noncomputable section
namespace ScheduledPrivateConstantFramesCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps Counts)
open ScheduledPrivateTraceCm (Visit jobs rawFrame rawTree)

variable {N : ℕ} {I : Reduced N}

def template (I : Reduced N) (ctx : T) (caps : Caps) (counts : Counts) :=
  rawFrame (rawTree I ctx caps 0 0 counts)

def frames (I : Reduced N) (ctx : T) (caps : Caps) (counts : Counts) (raw : ℕ) :=
  (List.replicate raw (template I ctx caps counts)).flatten

theorem jobs_eq (ctx : T) (caps : Caps) (counts : Counts) (vs : List (Visit I))
    (fixed : ∀ v ∈ vs, v.remaining = 0 ∧ v.launched = 0 ∧ v.counts = counts) :
    jobs ctx caps vs = frames I ctx caps counts vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨remaining, launched, count⟩ := fixed v (List.mem_cons_self)
    have rest := ih (fun w mem => fixed w (List.mem_cons_of_mem _ mem))
    change v.frame ctx caps ++ jobs ctx caps vs = _
    rw [rest]
    simp only [Visit.frame, Visit.boot, frames, List.length_cons, List.replicate_succ, List.flatten_cons,
      remaining, launched, count, template]

theorem factor_frames (ctx : T) (caps : Caps) (counts : Counts) (vs : List (Visit I)) (raw : ℕ)
    (fixed : ∀ v ∈ vs, v.remaining = 0 ∧ v.launched = 0 ∧ v.counts = counts)
    (visit : vs.length < raw) :
    frames I ctx caps counts raw =
      jobs ctx caps vs ++ (template I ctx caps counts ++ frames I ctx caps counts (raw - (vs.length+1))) := by
  have quota : vs.length + ((raw - (vs.length+1)) + 1) = raw := by omega
  conv_lhs => rw [← quota]
  rw [jobs_eq ctx caps counts vs fixed]
  simp only [frames, List.replicate_add, List.flatten_append, List.replicate_succ, List.flatten_cons]

end ScheduledPrivateConstantFramesCm

#print axioms ScheduledPrivateConstantFramesCm.jobs_eq
#print axioms ScheduledPrivateConstantFramesCm.factor_frames
