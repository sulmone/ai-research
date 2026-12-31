/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitArchiveKeys
public import BitYFeasibleNat
public import RetainedEmittedPrice
public import NarrowScheduledCapsCm
public import NarrowSourceRepliesFencesCm
public import NarrowSourceTicketBatchCm
public import BulkMarkedBatchJoinCm
import all BitArchiveKeys
import all BitYFeasibleNat
import all RetainedEmittedPrice

@[expose] public section

/-! A width shared by the exact field/prime/slope radix keys and the original
source tickets, including the exclusive fence after the final source. -/

noncomputable section
namespace BulkJoinRadixWidthCm

open BandShellRequestsCm (Request Label labels)
open BulkMarkedDictionaryCm (key)

def keyBits (fieldBound shellUpper : ℕ) : ℕ :=
  4 * (fieldBound.size + shellUpper.size)

def ticketBits (windows groups slots cap normBits : ℕ) : ℕ :=
  windows.size + groups.size + slots.size + cap.size + normBits.size

def width (fieldBound shellUpper windows groups slots cap normBits : ℕ) : ℕ :=
  keyBits fieldBound shellUpper + ticketBits windows groups slots cap normBits

def scheduledWidth (N fieldBound shellUpper windows slots normBits : ℕ) : ℕ :=
  width fieldBound shellUpper windows (8 * N.size) slots
    (NarrowScheduledCapsCm.sourceCap N) normBits

theorem key_fit {l : Label} {fieldBound shellUpper w : ℕ}
    (field : l.field ≤ fieldBound) (prime : l.prime ≤ shellUpper)
    (slope : l.slope.size ≤ l.prime.size) (room : keyBits fieldBound shellUpper ≤ w) :
    key l < 2 ^ w := by
  let v := fieldBound.size + shellUpper.size
  have fieldBits : l.field.size ≤ v := (Nat.size_le_size field).trans (by dsimp [v]; omega)
  have primeBits : l.prime.size ≤ v := (Nat.size_le_size prime).trans (by dsimp [v]; omega)
  have inner := BitArchiveKeys.pair_width primeBits (slope.trans primeBits)
  have outer := BitArchiveKeys.pair_width (fieldBits.trans (show v ≤ 2 * v by omega)) inner
  apply Nat.size_le.mp
  change (Nat.pair l.field (Nat.pair l.prime l.slope)).size ≤ w
  dsimp [keyBits] at room
  dsimp [v] at outer
  omega

theorem shell_key {r : Request} {l : Label} {fieldBound shellUpper w : ℕ}
    (mem : l ∈ labels r) (field : r.archive.field ≤ fieldBound)
    (upper : r.upper ≤ shellUpper) (room : keyBits fieldBound shellUpper ≤ w) :
    key l < 2 ^ w := by
  obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨low, high, _⟩ := (BandLowerDependenciesCm.prime_mem r.lower r.upper p _).mp inside
  have positive : 0 < p := (Nat.zero_le r.lower).trans_lt low
  exact key_fit (l := BandShellRequestsCm.address r p) field (high.trans upper)
    (BitArchiveKeys.positive_residue positive _) room

def bulkReport (r : Request) (fieldBound shellUpper w : ℕ)
    (field : r.archive.field ≤ fieldBound) (upper : r.upper ≤ shellUpper)
    (room : keyBits fieldBound shellUpper ≤ w) : BulkMarkedReportBatchCm.Report :=
  ⟨r, w, fun _ mem => shell_key mem field upper room⟩

def sourceReport (r : Request) (fieldBound shellUpper w : ℕ)
    (field : r.archive.field ≤ fieldBound) (upper : r.upper ≤ shellUpper)
    (room : keyBits fieldBound shellUpper ≤ w) : NarrowSourceTicketBatchCm.Report :=
  ⟨r, w, fun _ mem => shell_key mem field upper room⟩

theorem norm_label_count (r : Request) {cutoff normBits : ℕ}
    (verified : SmallPart.verified cutoff r.archive.algebraic.factors)
    (norm : (SmallPart.value r.archive.algebraic.factors).size ≤ normBits) :
    (labels r).length ≤ normBits :=
  (BandShellRequestsCm.label_count r).trans
    ((RetainedEmittedPrice.factor_length cutoff _ verified).le.trans norm)

theorem length_flatMap_le {A B : Type} (xs : List A) (f : A → List B) (bound : ℕ)
    (each : ∀ x ∈ xs, (f x).length ≤ bound) :
    (xs.flatMap f).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have head := each x List.mem_cons_self
    have tail := ih (fun y mem => each y (List.mem_cons_of_mem _ mem))
    simpa [Nat.add_comm] using Nat.add_le_add head tail

private theorem mul_lt_bits {a b i j : ℕ} (al : a < 2 ^ i) (bl : b < 2 ^ j) :
    a * b < 2 ^ (i + j) := by
  rw [pow_add]
  exact (Nat.mul_le_mul_left a bl.le).trans_lt
    (Nat.mul_lt_mul_of_pos_right al (by positivity))

theorem ticket_span {source : List Request} {windows groups slots cap normBits w : ℕ}
    (rows : source.length ≤ windows * groups * slots * cap)
    (each : ∀ r ∈ source, (labels r).length ≤ normBits)
    (room : ticketBits windows groups slots cap normBits ≤ w) :
    NarrowSourceRepliesFencesCm.span source < 2 ^ w := by
  have count : NarrowSourceRepliesFencesCm.span source ≤ source.length * normBits := by
    simpa only [List.length_flatMap, NarrowSourceRepliesFencesCm.span] using
      length_flatMap_le source labels normBits each
  have wg := mul_lt_bits (Nat.lt_size_self windows) (Nat.lt_size_self groups)
  have wgs := mul_lt_bits wg (Nat.lt_size_self slots)
  have wgsc := mul_lt_bits wgs (Nat.lt_size_self cap)
  have all := mul_lt_bits wgsc (Nat.lt_size_self normBits)
  have pay := count.trans (Nat.mul_le_mul_right normBits rows)
  exact (pay.trans_lt all).trans_le (Nat.pow_le_pow_right (by decide) room)

theorem scheduled_fit {N fieldBound shellUpper windows slots normBits cutoff : ℕ}
    (source : List Request)
    (rows : source.length ≤ windows * (8 * N.size) * slots * NarrowScheduledCapsCm.sourceCap N)
    (field : ∀ r ∈ source, r.archive.field ≤ fieldBound)
    (upper : ∀ r ∈ source, r.upper ≤ shellUpper)
    (verified : ∀ r ∈ source, SmallPart.verified cutoff r.archive.algebraic.factors)
    (norm : ∀ r ∈ source, (SmallPart.value r.archive.algebraic.factors).size ≤ normBits) :
    let w := scheduledWidth N fieldBound shellUpper windows slots normBits
    NarrowSourceRepliesFencesCm.span source < 2 ^ w ∧
      (∀ l ∈ source.flatMap labels, key l < 2 ^ w) := by
  intro w
  have ticketRoom : ticketBits windows (8 * N.size) slots
      (NarrowScheduledCapsCm.sourceCap N) normBits ≤ w := by
    dsimp [w, scheduledWidth, width]
    omega
  have keyRoom : keyBits fieldBound shellUpper ≤ w := by
    dsimp [w, scheduledWidth, width]
    omega
  refine ⟨ticket_span rows (fun r hr => norm_label_count r (verified r hr) (norm r hr)) ticketRoom, ?_⟩
  intro l mem
  obtain ⟨r, hr, label⟩ := List.mem_flatMap.mp mem
  exact shell_key label (field r hr) (upper r hr) keyRoom

/-- Lists indexed by the scheduled windows, address groups, and coefficient
slots. Each slot keeps the sources emitted from its one capped carrier. -/
def emittedSources (frames : List (List (List (List Request)))) : List Request :=
  frames.flatMap (fun groups => groups.flatMap (fun slots => slots.flatMap id))

theorem emitted_bound (frames : List (List (List (List Request))))
    {windows groups slots cap : ℕ} (frameBound : frames.length ≤ windows)
    (groupBound : ∀ x ∈ frames, x.length ≤ groups)
    (slotBound : ∀ x ∈ frames, ∀ y ∈ x, y.length ≤ slots)
    (rowBound : ∀ x ∈ frames, ∀ y ∈ x, ∀ z ∈ y, z.length ≤ cap) :
    (emittedSources frames).length ≤ windows * groups * slots * cap := by
  have eachWindow : ∀ x ∈ frames, (x.flatMap (fun y => y.flatMap id)).length ≤ groups * (slots * cap) := by
    intro x hx
    have eachGroup : ∀ y ∈ x, (y.flatMap id).length ≤ slots * cap := by
      intro y hy
      exact (length_flatMap_le y id cap (rowBound x hx y hy)).trans
        (Nat.mul_le_mul_right cap (slotBound x hx y hy))
    exact (length_flatMap_le x (fun y => y.flatMap id) (slots * cap) eachGroup).trans
      (Nat.mul_le_mul_right (slots * cap) (groupBound x hx))
  have total := (length_flatMap_le frames (fun x => x.flatMap (fun y => y.flatMap id))
    (groups * (slots * cap)) eachWindow).trans
    (Nat.mul_le_mul_right (groups * (slots * cap)) frameBound)
  simpa only [emittedSources, Nat.mul_assoc] using total

theorem emitted_keys (reports : List BulkMarkedReportBatchCm.Report) (w : ℕ)
    (same : ∀ r ∈ reports, r.width = w) :
    ∀ e ∈ BulkMarkedBatchJoinCm.entries reports, key e.tag < 2 ^ w := by
  intro e mem
  obtain ⟨r, hr, occurred⟩ := List.mem_flatMap.mp mem
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp occurred
  obtain ⟨label, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hj).1
  change key label.1 < 2 ^ w
  rw [← same r hr]
  exact r.fit label.1 label.2

open BitTape BitXCode
open BitYFeasible (Num)

/-- Use the numeric tapes which already hold the rounded limits and counts.
Only binary lengths, constant multiplication, and addition are required. -/
theorem scheduled_width_fast {S : Type} {e : S → T}
    {room n fieldBound shellUpper windows slots normBits : S → ℕ}
    (input : Num e room n) (field : Num e room fieldBound)
    (upper : Num e room shellUpper) (window : Num e room windows)
    (slot : Num e room slots) (norm : Num e room normBits)
    (sourceCap : Num e room (fun s => NarrowScheduledCapsCm.sourceCap (n s))) :
    Num e room (fun s => scheduledWidth (n s) (fieldBound s) (shellUpper s)
      (windows s) (slots s) (normBits s)) := by
  have groups := (Num.const 8 : Num e room (fun _ => 8)).mul input.size
  have keys := (Num.const 4 : Num e room (fun _ => 4)).mul (field.size.add upper.size)
  have tickets := ((((window.size.add groups.size).add slot.size).add sourceCap.size).add norm.size)
  exact keys.add tickets


/-- The separate live bulk radix width is computed from the saved input. -/
def physicalWidth (N : ℕ) : ℕ := 32 * (N.size + 1)

theorem width_mul (a b : ℕ) : (a * b).size ≤ a.size + b.size :=
  Nat.size_le.mpr (mul_lt_bits (Nat.lt_size_self a) (Nat.lt_size_self b))

theorem physical_room_of_bound {N fieldBound shellUpper windows slots normBits bound : ℕ}
    (boundBits : bound.size ≤ 2 * (N.size + 1))
    (field : fieldBound ≤ bound) (shell : shellUpper ≤ bound)
    (window : windows ≤ bound) (slot : slots ≤ bound)
    (cap : NarrowScheduledCapsCm.sourceCap N ≤ bound) (norm : normBits ≤ bound) :
    scheduledWidth N fieldBound shellUpper windows slots normBits ≤ physicalWidth N := by
  have hField := (Nat.size_le_size field).trans boundBits
  have hShell := (Nat.size_le_size shell).trans boundBits
  have hWindow := (Nat.size_le_size window).trans boundBits
  have hSlot := (Nat.size_le_size slot).trans boundBits
  have hCap := (Nat.size_le_size cap).trans boundBits
  have hNorm := (Nat.size_le_size norm).trans boundBits
  have groupBits := width_mul 8 N.size
  have eight : (8 : ℕ).size = 4 := by decide
  rw [eight] at groupBits
  have self := BitYSparse.self_size N.size
  unfold scheduledWidth width keyBits ticketBits physicalWidth
  omega

theorem physical_room {N fieldBound shellUpper windows slots normBits : ℕ}
    (field : fieldBound ≤ N) (shell : shellUpper ≤ N)
    (window : windows ≤ N) (slot : slots ≤ N)
    (cap : NarrowScheduledCapsCm.sourceCap N ≤ N) (norm : normBits ≤ N) :
    scheduledWidth N fieldBound shellUpper windows slots normBits ≤ physicalWidth N :=
  physical_room_of_bound (by omega) field shell window slot cap norm

theorem physical_room_square {N fieldBound shellUpper windows slots normBits : ℕ}
    (field : fieldBound ≤ N * N) (shell : shellUpper ≤ N * N)
    (window : windows ≤ N * N) (slot : slots ≤ N * N)
    (cap : NarrowScheduledCapsCm.sourceCap N ≤ N * N) (norm : normBits ≤ N * N) :
    scheduledWidth N fieldBound shellUpper windows slots normBits ≤ physicalWidth N :=
  physical_room_of_bound ((width_mul N N).trans (by omega)) field shell window slot cap norm

theorem physical_key_room {N fieldBound shellUpper windows slots normBits : ℕ}
    (room : scheduledWidth N fieldBound shellUpper windows slots normBits ≤ physicalWidth N) :
    keyBits fieldBound shellUpper ≤ physicalWidth N := by
  unfold scheduledWidth width at room
  omega

theorem physical_fit {N fieldBound shellUpper windows slots normBits : ℕ} {source : List Request}
    (room : scheduledWidth N fieldBound shellUpper windows slots normBits ≤ physicalWidth N)
    (fit : let w := scheduledWidth N fieldBound shellUpper windows slots normBits
      NarrowSourceRepliesFencesCm.span source < 2 ^ w ∧
        (∀ l ∈ source.flatMap labels, key l < 2 ^ w)) :
    NarrowSourceRepliesFencesCm.span source < 2 ^ physicalWidth N ∧
      (∀ l ∈ source.flatMap labels, key l < 2 ^ physicalWidth N) := by
  have larger : (2 : ℕ) ^ scheduledWidth N fieldBound shellUpper windows slots normBits ≤
      2 ^ physicalWidth N := Nat.pow_le_pow_right (by decide) room
  exact ⟨fit.1.trans_le larger, fun l mem => (fit.2 l mem).trans_le larger⟩

theorem physical_width_fast {S : Type} {e : S → T} {room n : S → ℕ}
    (input : Num e room n) : Num e room (fun s => physicalWidth (n s)) :=
  (Num.const 32).mul (input.size.add (Num.const 1))

end BulkJoinRadixWidthCm

#print axioms BulkJoinRadixWidthCm.scheduled_fit
#print axioms BulkJoinRadixWidthCm.emitted_bound
#print axioms BulkJoinRadixWidthCm.emitted_keys
#print axioms BulkJoinRadixWidthCm.scheduled_width_fast
#print axioms BulkJoinRadixWidthCm.physical_room
#print axioms BulkJoinRadixWidthCm.physical_room_square
#print axioms BulkJoinRadixWidthCm.physical_fit
#print axioms BulkJoinRadixWidthCm.physical_width_fast
