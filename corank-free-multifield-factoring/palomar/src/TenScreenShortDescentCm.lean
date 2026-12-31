/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenPrivateSlotCm
public import BitTapeSharpSources
public import BitYSparseSlot
import all BitTapeSharpSources
import all BitYSparseSlot

public section

/-! Pass the actual ten-screen factor list to the private factor
controller on the same resident context and unread coin suffix. -/
noncomputable section
namespace TenScreenShortDescentCm

open BitTape BitXCode BitYCost
open TreeIO (state width)
open MainPrivateScreenReports (State initial)
open MainPrivateScreenScan (Caps Counts)
open PrivateCanonicalProduct (PairCode)
open ConfigurablePrivateScreensCm (Window scan Charged charge)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial primes)
open BitTape.Private
open BitYPrivate (rowTree factorsTree)
open BitTape.Probe.Cache (Load packet Prepared)

set_option autoImplicit false
set_option maxRecDepth 24200
set_option maxHeartbeats 2300000

variable {N a : ℕ}

private theorem full_of_charge {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {windows : List Window} {start : State a} {coins tail : List Bool} {result : Option (State a)} {work : ℕ}
    (record : Charged rh grh N windows start coins result tail work) :
    ∀ out : State a, result = some out → out.remaining = 1 := by
  induction record with
  | finish s coins =>
    intro out exactResult
    by_cases done : s.remaining = 1
    · rw [ite_eq_left done] at exactResult
      cases exactResult
      exact done
    · rw [ite_eq_right done] at exactResult
      cases exactResult
  | rejected _ _ => intro _ impossible; cases impossible
  | next _ _ _ ih => exact ih

theorem full_factors (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {windows : List Window} {start out : State a} {coins tail : List Bool}
    (read : scan rh grh N windows start coins = some (some out, tail)) :
    out.remaining = 1 ∧ SmallPart.value out.factors = a := by
  obtain ⟨_, traced⟩ := charge read
  have done := full_of_charge traced out rfl
  exact ⟨done, by simpa only [done, Nat.mul_one] using out.product⟩

private theorem factors_eq (fs : SmallPart.Factors) : factorsTree fs = Private.Log.factorsTree fs := by
  induction fs with
  | nil => rfl
  | cons pe rest ih =>
    change T.pair (T.pair (num pe.1) (num pe.2)) (factorsTree rest) =
      T.pair (T.pair (num pe.1) (num pe.2)) (Private.Log.factorsTree rest)
    rw [ih]

@[expose] def ready (ctx : T) (row : PrivateChronological.Row N) (out : State row.endpoint.a) : T :=
  .pair ctx (TenScreenPrivateSlotCm.output row (some out))

@[expose] def reply (ctx : T) (row : PrivateChronological.Row N) (out : State row.endpoint.a)
    (result : Outcome N Records) : T :=
  .pair ctx (.pair (rowTree row) (.pair (factorsTree out.factors) (FactorScan.tree result)))

@[expose] def screenOpen : T := .pair (T.arg.mk (.literal (.bit true))) .nil

private def screenCloseBody : T :=
  let result := T.arg.fst
  let ctx := T.arg.snd.fst.snd.snd.snd
  .branch result (.literal (.pair .nil .nil)) ((ctx.mk result).mk (.literal (.bit true)))

def screenClose : T := .pair screenCloseBody .nil

def screened : Draw.Block Pair.Port :=
  Suspend.step screenOpen screenClose TenScreenPrivateSlotCm.block

private theorem screen_open (x : T) : Call screenOpen x (.pair x (.bit true)) 15 := by
  apply Call.body
  exact (Within.arg.mk (Within.literal (y := T.bit true))).mono (show _ ≤ 15 by decide)

private theorem screen_close (ctx : T) (pair : PairCode) (caps : Caps) (h b : ℕ) (counts : Counts)
    (row : PrivateChronological.Row N) (windows : List Window) (out : State row.endpoint.a) :
    Call screenClose (.pair (TenScreenPrivateSlotCm.output row (some out))
      (TenScreenPrivateSlotCm.input ctx pair caps h b counts row windows))
      (.pair (ready ctx row out) (.bit true)) 40 := by
  apply Call.body
  let e := TreeIO.frame screenCloseBody (.pair (TenScreenPrivateSlotCm.output row (some out))
    (TenScreenPrivateSlotCm.input ctx pair caps h b counts row windows)) .nil
  have a : Within T.arg e (.pair (TenScreenPrivateSlotCm.output row (some out))
      (TenScreenPrivateSlotCm.input ctx pair caps h b counts row windows)) 2 := .arg
  have resident := a.right.left.right.right.right
  exact (a.left.yes ((resident.mk a.left).mk (Within.literal (y := T.bit true)))).mono (show _ ≤ 40 by decide)

def screenPrice (ctx : T) (pair : PairCode) (caps : Caps) (h b : ℕ) (counts : Counts)
    (row : PrivateChronological.Row N) (out : State row.endpoint.a) (windows : List Window) (work : ℕ) : ℕ :=
  let input := TenScreenPrivateSlotCm.input ctx pair caps h b counts row windows
  Suspend.roundFee screenOpen screenClose input input (TenScreenPrivateSlotCm.output row (some out))
    (ready ctx row out) true true 15 40 work

private def sourceOpen : T :=
  .pair ((T.arg.fst.mk T.arg.snd.snd).mk (.literal (.bit true))) .nil

private def sourceClose : T :=
  .pair ((T.arg.snd.fst.mk (T.arg.snd.snd.fst.mk (T.arg.snd.snd.snd.mk T.arg.fst))).mk
    (.literal (.bit false))) .nil

private theorem source_open (ctx : T) (row : PrivateChronological.Row N) (out : State row.endpoint.a) :
    Call sourceOpen (ready ctx row out) (.pair (FactorScan.input ctx out.factors) (.bit true)) 20 := by
  apply Call.body
  unfold FactorScan.input
  rw [← factors_eq out.factors]
  exact ((Within.arg.left.mk Within.arg.right.right).mk (Within.literal (y := T.bit true))).mono
    (show _ ≤ 20 by decide)

private theorem source_close (ctx : T) (row : PrivateChronological.Row N) (out : State row.endpoint.a)
    (result : Outcome N Records) :
    Call sourceClose (.pair (FactorScan.tree result) (ready ctx row out))
      (.pair (reply ctx row out result) (.bit false)) 25 := by
  apply Call.body
  let data := T.pair (FactorScan.tree result) (ready ctx row out)
  have x : Within T.arg (TreeIO.frame sourceClose.left data .nil) data 2 := .arg
  have payload := x.right.right.left.mk (x.right.right.right.mk x.left)
  exact ((x.right.left.mk payload).mk (Within.literal (y := T.bit false))).mono (show _ ≤ 25 by decide)

def lap (P : Draw.Block Pair.Port) : Draw.Block Pair.Port := Suspend.step sourceOpen sourceClose (FactorScan.block P)
def block (P : Draw.Block Pair.Port) : Draw.Block Pair.Port := screened.seq ((lap P).again .second)

def descentPrice (ctx : T) (row : PrivateChronological.Row N) (out : State row.endpoint.a)
    (result : Outcome N Records) (W : ℕ) : ℕ :=
  Suspend.roundFee sourceOpen sourceClose (ready ctx row out) (FactorScan.input ctx out.factors)
    (FactorScan.tree result) (reply ctx row out result) true false 20 25
    (FactorScan.price N W (width ctx) out.factors.length) + 2 + 1

/-- The accepted factor list is consumed with its actual residual
coin suffix. The record still carries the original row and factors. -/
theorem run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {P : Draw.Block Pair.Port} {src : Trial N}
    (ctx : T) (pair : PairCode) (caps : Caps) (h b : ℕ) (counts : Counts)
    (row : PrivateChronological.Row N) (positive : 0 < row.endpoint.a) (fits : row.endpoint.a ≤ N)
    (windows : Fin 10 → Window) (out : State row.endpoint.a) (W : ℕ)
    (serve : Entry.Served P ctx N W src) {coins middle tail : List Bool} {result : Outcome N Records}
    (read : scan rh grh N (List.ofFn windows) (initial row.endpoint.a positive) coins =
      some (some out, middle))
    (descent : primes src out.factors middle = some (result, tail)) :
    SmallPart.value out.factors = row.endpoint.a ∧ width (FactorScan.tree result) ≤ FactorScan.bound N W ∧
    ∃ used work, coins = used ++ tail ∧
      (block P).Exec (state (TenScreenPrivateSlotCm.input ctx pair caps h b counts row (List.ofFn windows)) true)
        (state (reply ctx row out result) false) used
        (screenPrice ctx pair caps h b counts row out (List.ofFn windows)
          (TenScreenPrivateSlotCm.price ctx pair caps h b counts row positive (List.ofFn windows) (some out) (work+1))
          + 1 + descentPrice ctx row out result W) := by
  have exactNorm := (full_factors rh grh read).2
  obtain ⟨pre, screenWork, split, screenedRun⟩ :=
    TenScreenPrivateSlotCm.run rh grh ctx pair caps h b counts row positive fits windows read
  have screens := Suspend.go (screen_open _) screenedRun
    (screen_close ctx pair caps h b counts row (List.ofFn windows) out)
  have prod : SmallPart.value out.factors ≤ N := exactNorm.symm ▸ fits
  obtain ⟨later, unread, sized, descendants⟩ := FactorScan.exec serve out.valid prod descent
  have stage := Suspend.go (source_open ctx row out) descendants (source_close ctx row out result)
  have descentRun := Suspend.once stage
  refine ⟨exactNorm, sized, pre ++ later, screenWork, ?_, ?_⟩
  · rw [split, unread, List.append_assoc]
  · exact screens.seq descentRun

/-- A discarded screen returns without entering the per-prime callback. -/
theorem discarded (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (P : Draw.Block Pair.Port)
    (ctx : T) (pair : PairCode) (caps : Caps) (h b : ℕ) (counts : Counts)
    (row : PrivateChronological.Row N) (positive : 0 < row.endpoint.a) (fits : row.endpoint.a ≤ N)
    (windows : Fin 10 → Window) {coins tail : List Bool}
    (read : scan rh grh N (List.ofFn windows) (initial row.endpoint.a positive) coins = some (none, tail)) :
    let data := TenScreenPrivateSlotCm.input ctx pair caps h b counts row (List.ofFn windows)
    ∃ used work, coins = used ++ tail ∧
      (block P).Exec (state data true) (state .nil false) used
        (Suspend.roundFee screenOpen screenClose data data .nil .nil true false 15 40
          (TenScreenPrivateSlotCm.price ctx pair caps h b counts row positive (List.ofFn windows) none (work+1))
          + 1 + 1) := by
  intro data
  obtain ⟨used, work, split, screen⟩ :=
    TenScreenPrivateSlotCm.run rh grh ctx pair caps h b counts row positive fits windows read
  have closed : Call screenClose (.pair .nil data) (.pair .nil (.bit false)) 40 := by
    apply Call.body
    exact (Within.arg.left.no (Within.literal (y := T.pair .nil .nil))).mono (show _ ≤ 40 by decide)
  have paid := Suspend.go (active := false) (screen_open data) screen closed
  exact ⟨used, work, split, by simpa only [block, screened, TenScreenPrivateSlotCm.output, List.append_nil] using
    (paid.seq (Suspend.bypass (P := lap P) (y := .nil)))⟩

/-- The returned multiplicities agree with the original verified
list, and each word came from its recorded prime's actual callback. -/
theorem records_origin {src : Trial N} {s : State a} {coins tail : List Bool} {rs : Records}
    (bound : SmallPart.value s.factors ≤ N) (returned : primes src s.factors coins = some (.row rs, tail)) :
    rs.map Prod.fst = s.factors ∧ BitYSparse.Origin src rs := by
  obtain ⟨labels, actual⟩ := BitYSparse.primes_origin src s.factors coins tail rs returned
  exact ⟨labels, labels.symm ▸ s.valid, labels.symm ▸ bound, actual⟩

/-- Brown's stock Main reader uses the same resident packet and pays
the existing per-prime allowance. -/
theorem stock_paid {k : ℕ} (late : 15 ≤ k) : ∃ W, Entry.Spec Sharp.primes k W :=
  Sharp.private_paid late

end TenScreenShortDescentCm

#print axioms TenScreenShortDescentCm.run
#print axioms TenScreenShortDescentCm.records_origin
#print axioms TenScreenShortDescentCm.stock_paid
