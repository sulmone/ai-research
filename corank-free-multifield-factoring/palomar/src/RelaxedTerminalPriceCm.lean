module

public import TerminalExitCm

@[expose] public section

/-! The charged terminal search preserves the mounted raw quota exponent
at fixed depth. Only the distinct terminal keys multiply that exponent. -/
noncomputable section
namespace RelaxedTerminalPriceCm

open BitTape BitYBackend Filter
open RelaxedDispatchCm (Mount)
open RelaxedDispatchCm.Mount (Ready)
open RelaxedDescentCm (fare fixed area reportUnit rawCost desk depth)
open BitTape.Public (Field)
open LateInternalGatePrices (genus)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {X : ℕ → Type} {N : ℕ} {a b : ℝ}

private theorem area_mono (c : Mount N) (W : ℕ) {h H : ℕ} (le : h ≤ H) :
    area c W h ≤ area c W H := by
  have output := BitTape.Private.Source.output_mono (N := N) (P := desk c W) le
  unfold area
  omega

private theorem fixed_mono (c : Mount N) (W : ℕ) {h H : ℕ} (le : h ≤ H) :
    fixed c W h ≤ fixed c W H := by
  unfold fixed
  gcongr
  exact area_mono c W le

private theorem fare_area_mono (c : Mount N) (W alg : ℕ) {h H : ℕ} (room : h ≤ H) (level : ℕ) :
    fare c W h alg level ≤ fare c W H alg level := by
  induction level with
  | zero => exact fixed_mono c W room
  | succ level ih =>
    exact Private.Source.bill_mono (fixed_mono c W room) le_rfl le_rfl ih le_rfl le_rfl le_rfl le_rfl

private theorem fare_depth_mono (c : Mount N) (W H alg : ℕ) :
    Monotone (fare c W H alg) := by
  apply monotone_nat_of_le_succ
  intro level
  induction level with
  | zero => exact Nat.le_add_right _ _
  | succ level ih =>
    exact Private.Source.bill_mono le_rfl le_rfl le_rfl ih le_rfl le_rfl le_rfl le_rfl

def searchBound (c : Mount N) (W alg H : ℕ) : ℕ := fare c W H alg H + fixed c W H

theorem search_price_le (c : Mount N) (W alg H : ℕ) (room : depth c ≤ H) :
    RelaxedDescentCm.price c W alg ≤ searchBound c W alg H := by
  exact Nat.add_le_add
    ((fare_area_mono c W alg room _).trans (fare_depth_mono c W H alg room))
    (fixed_mono c W room)

variable {cfg : ∀ N, X N → Mount N} {width alg : Cost X}

private theorem span_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size)) :
    Rate 0 (fun N x => (cfg N x).span (width N x)) :=
  ((Public.span_rate physical).add ((Rate.c 4).left rational)).add (.c 1)

private theorem unit_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size)) :
    Rate 0 (fun N x => reportUnit (cfg N x) (width N x)) :=
  ((Rate.bits.add (span_rate physical rational)).add (.c 2)).pow _

private theorem desk_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size)) :
    Rate 0 (fun N x => desk (cfg N x) (width N x)) :=
  ((unit_rate physical rational).add (span_rate physical rational)).add (.c 200)

private theorem area_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size)) (H : ℕ) :
    Rate 0 (fun N x => area (cfg N x) (width N x) H) := by
  have saved := ((desk_rate physical rational).add (.c 10)).left ((Rate.bits.add (.c 4)).pow H)
  have bank := (((Public.budget_rate physical).add (.c 110)).add (span_rate physical rational)).add saved
  exact (bank.add Rate.bits).add (.c 1)

private theorem work_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size)) :
    Rate 0 (fun N x => Trial.Auxiliary.work
      (Trial.Auxiliary.exponent RelaxedDispatchCm.Mount.coefficient ScreenReport.exponent)
      N ((cfg N x).span (width N x))) := by
  have span := span_rate physical rational
  have desk := desk_rate physical rational
  exact (((Public.fee_rate _ (((Rate.c 2).left span).add (.c 20))).add (Public.susp_rate _ _ desk)).add
    (Public.susp_rate _ _ desk)).add (.c 5)

private theorem fixed_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size)) (H : ℕ) :
    Rate 0 (fun N x => fixed (cfg N x) (width N x) H) :=
  (((area_rate physical rational H).add (.c H)).add (.c 2)).pow _

private theorem fare_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size))
    (rationalScreen : Rate 0 (fun N x => genus (cfg N x).rational))
    (algebraicScreen : Rate 0 alg)
    (raw : Rate a (fun N x => (cfg N x).field.raw))
    (algebraic : Rate a (fun N x => (cfg N x).field.alg)) (H h : ℕ) :
    Rate a (fun N x => fare (cfg N x) (width N x) H (alg N x) h) := by
  have fixed := fixed_rate physical rational H
  have rawPrice := (work_rate physical rational).add ((unit_rate physical rational).left rationalScreen)
  have fixedWiden := fixed.widen raw.sign
  induction h with
  | zero => exact fixedWiden
  | succ h ih =>
    have returned := ((Rate.c 2).left fixed).widen raw.sign
    have child := Public.cand_rate.left (((Rate.bits.add (.c 1)).add (.c 1)).left (ih.add returned))
    have once := (raw.add ((Rate.c (X := X) 1).widen raw.sign)).right fixed
    exact fixedWiden.add (((once.add (raw.right rawPrice)).add (algebraic.right algebraicScreen)).add child)

theorem search_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size))
    (rationalScreen : Rate 0 (fun N x => genus (cfg N x).rational))
    (algebraicScreen : Rate 0 alg)
    (raw : Rate a (fun N x => (cfg N x).field.raw))
    (algebraic : Rate a (fun N x => (cfg N x).field.alg)) (H : ℕ)
    (depthBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N, depth (cfg N x) ≤ H) :
    Rate a (fun N x => RelaxedDescentCm.price (cfg N x) (width N x) (alg N x)) := by
  have bound : Rate a (fun N x => searchBound (cfg N x) (width N x) (alg N x) H) :=
    (fare_rate physical rational rationalScreen algebraicScreen raw algebraic H H).add
      ((fixed_rate physical rational H).widen raw.sign)
  exact bound.mono (depthBound.mono fun N limited x => search_price_le _ _ _ _ (limited x))

private theorem resident_width_le {c : Mount N} {W : ℕ} (ready : Ready c W) :
    TreeIO.width (RelaxedTerminalQueueCm.context c) ≤ Field.span W := by
  have data := Field.data_width ready.sized (List.suffix_refl (c.field.S.first :: c.field.S.tail))
  unfold RelaxedTerminalQueueCm.context Field.span
  simp only [TreeIO.pair_width, TreeIO.nil_width]
  omega

/-- Per-terminal-request cost, with no extra multiplication by the
number of levels at exponential scale. -/
def lapBound (c : Mount N) (W alg H : ℕ) : ℕ :=
  2 * (4 * W + 3) + 2 * Field.span W + 4 + 1 + (2 * (W + 2) + 2) +
    1 + (searchBound c W alg H + 1 + TerminalLedgerCm.frameCost W (area c W H)) + 1 + 1 + 2

theorem lap_price_le {c : Mount N} {W : ℕ} (ready : Ready c W) (alg H w p : ℕ)
    (depthBound : depth c ≤ H) (widthFits : w ≤ W) (primeFits : p.size ≤ W) :
    RelaxedTerminalQueueCm.lapPrice c W alg w p + 2 ≤ lapBound c W alg H := by
  have context := resident_width_le ready
  have label := Genus.width_num p
  have area := area_mono c W depthBound
  have search := search_price_le c W alg H depthBound
  unfold RelaxedTerminalQueueCm.lapPrice RelaxedTerminalQueueCm.loadPrice
    RelaxedTerminalQueueCm.label RelaxedLedgerCm.price lapBound TerminalLedgerCm.frameCost
  simp only [TreeIO.pair_width, TreeIO.nil_width]
  omega

private theorem lap_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size))
    (rationalScreen : Rate 0 (fun N x => genus (cfg N x).rational))
    (algebraicScreen : Rate 0 alg)
    (raw : Rate a (fun N x => (cfg N x).field.raw))
    (algebraic : Rate a (fun N x => (cfg N x).field.alg)) (H : ℕ) :
    Rate a (fun N x => lapBound (cfg N x) (width N x) (alg N x) H) := by
  have search := (fare_rate physical rational rationalScreen algebraicScreen raw algebraic H H).add
    ((fixed_rate physical rational H).widen raw.sign)
  have labels := (Rate.c 2).left (((Rate.c 4).left physical).add (.c 3))
  have resident := (Rate.c 2).left (Public.span_rate physical)
  have counters := ((Rate.c 2).left (physical.add (.c 2))).add (.c 2)
  have load := (((labels.add resident).add (.c 4)).add (.c 1)).add counters
  have framed := ((((Rate.c 2).left (physical.add (.c 2))).add
    ((Rate.c 6).left (area_rate physical rational H))).add (.c 8)).widen raw.sign
  have one := (Rate.c (X := X) 1).widen raw.sign
  exact (((((load.widen raw.sign).add one).add ((search.add one).add framed)).add one).add one).add
    ((Rate.c 2).widen raw.sign)

theorem queue_price_le {c : Mount N} {W : ℕ} (ready : Ready c W) (alg H w : ℕ)
    (depthBound : depth c ≤ H) (widthFits : w ≤ W) (keys : List ℕ) (primeFits : ∀ p ∈ keys, p.size ≤ W) :
    RelaxedTerminalQueueCm.price c W alg w keys ≤ keys.length * lapBound c W alg H := by
  induction keys with
  | nil => simp [RelaxedTerminalQueueCm.price]
  | cons p keys ih =>
    have first := lap_price_le ready alg H w p depthBound widthFits (primeFits p List.mem_cons_self)
    have later := ih (fun q mem => primeFits q (List.mem_cons_of_mem _ mem))
    rw [RelaxedTerminalQueueCm.price, List.length_cons, Nat.succ_mul]
    omega

variable {requests : ∀ N, X N → List (List ℕ)}

private theorem key_frame_rate (wRate : Rate 0
    (fun N x => AnchorBandBody.codeWidth (requests N x)))
    (keys : Rate b (fun N x => (AnchorBandBody.keys (requests N x)).length)) :
    Rate b (fun N x => TerminalKeyFramesCm.price (AnchorBandBody.codeWidth (requests N x))
      (AnchorBandBody.keys (requests N x)).length) := by
  have one := (Rate.c (X := X) 1).widen keys.sign
  have scan := keys.right (((Rate.c 12).left wRate).add (.c 24))
  have result := keys.right (((Rate.c 5).left wRate).add (.c 7))
  exact (scan.add one).add (result.add one)

/-- The logarithmic request width and fixed-depth frame overhead are
subexponential. Distinct keys multiply the search rate; the incoming
occurrence bound pays for the physical dictionary. -/
theorem terminal_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size))
    (rationalScreen : Rate 0 (fun N x => genus (cfg N x).rational))
    (algebraicScreen : Rate 0 alg)
    (raw : Rate a (fun N x => (cfg N x).field.raw))
    (algebraic : Rate a (fun N x => (cfg N x).field.alg))
    (keys : Rate b (fun N x => (AnchorBandBody.keys (requests N x)).length))
    (occurrences : Rate (a + b) (fun N x => (Packing.Emit.pairs (requests N x) 0).length))
    (H : ℕ) (mounts : ∀ᶠ N : ℕ in atTop, ∀ x : X N, Ready (cfg N x) (width N x) ∧
      depth (cfg N x) ≤ H ∧ AnchorBandBody.codeWidth (requests N x) ≤ width N x) :
    Rate (a + b) (fun N x => TerminalExitCm.price (cfg N x) (width N x) (alg N x) (requests N x)) := by
  have wRate := physical.mono (mounts.mono fun N mounted x => (mounted x).2.2)
  have one := (Rate.c (X := X) 1).widen occurrences.sign
  have prepare : Rate (a + b) (fun N x => TerminalRequestsCm.preparePrice (requests N x)) :=
    ((((Packing.Demand.Dictionary.rate wRate occurrences).add one).add
      ((key_frame_rate wRate keys).widen (by have := raw.sign; linarith))).add one).add one
  have lap := lap_rate physical rational rationalScreen algebraicScreen raw algebraic H
  have total : Rate (a + b) (fun N x => RelaxedTerminalQueueCm.price
      (cfg N x) (width N x) (alg N x) (AnchorBandBody.codeWidth (requests N x))
      (AnchorBandBody.keys (requests N x))) := by
    apply (lap.mul keys).mono
    filter_upwards [mounts] with N measured
    intro x
    obtain ⟨ready, depthBound, widthFits⟩ := measured x
    rw [mul_comm]
    apply queue_price_le ready _ H _ depthBound widthFits
    intro p mem
    exact (Nat.size_le.mpr (Packing.Demand.Dictionary.keys_fit (requests N x) p mem)).trans widthFits
  have exitCost := (((Rate.c (X := X) 5).left Rate.bits).add (.c 14)).widen occurrences.sign
  exact (((prepare.add one).add (total.add one)).add one).add exitCost

/-- The complete returned-word width is subexponential at bounded
mounted depth and subexponential tape dimensions. -/
theorem mounted_area_rate (physical : Rate 0 width)
    (rational : Rate 0 (fun N x => (cfg N x).rational.size)) (H : ℕ)
    (depthBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N, depth (cfg N x) ≤ H) :
    Rate 0 (fun N x => area (cfg N x) (width N x) (depth (cfg N x))) :=
  (area_rate physical rational H).mono
    (depthBound.mono fun _N fitted x => area_mono _ _ (fitted x))

end RelaxedTerminalPriceCm

#print axioms RelaxedTerminalPriceCm.search_rate
#print axioms RelaxedTerminalPriceCm.lap_price_le
#print axioms RelaxedTerminalPriceCm.terminal_rate
