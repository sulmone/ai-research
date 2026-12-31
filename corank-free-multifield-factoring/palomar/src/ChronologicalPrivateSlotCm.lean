/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateRowChronologyCm

public section

/-! Put a genuinely reached ten-screen reply in the fixed private
prefix. An exhausted reply bypasses the writer, so it contributes no row. -/
noncomputable section
namespace ChronologicalPrivateSlotCm

open BitTape BitXCode BitTape.Packing
open KalaiClassLaw (Reduced)
open MainPrivateScreenReports (State initial)
open MainPrivateScreenScan (Caps Counts)
open ConfigurablePrivateScreensCm (Window windowsTree scan)

abbrev Tape := TenScreenLiveSlotCm.Tape ⊕ Unit

@[expose] def bank (m : Store TenScreenLiveSlotCm.Tape Cell) (privateTape : List Cell) : Store Tape Cell
  | .inl i => m i
  | .inr _ => privateTape

private def slotLink : Link TenScreenLiveSlotCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def ledgerLink : Link Bool Tape where
  toSlot | false => some (.inl (.inl .x)) | true => some (.inr ())
  fromSlot | .inl (.inl .x) => some false | .inr () => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((i | b) | u) j h
    · cases i <;> cases h
      rfl
    · cases h
    · cases u
      cases h
      rfl

private def appended := (ledgerLink.subcall PrivateRowChronologyCm.appendRow).draw
private def halt := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw
private def retained (v : View Tape Cell) := decide (v (.inl (.inl .second)) = some (.bit true))

def block := (slotLink.drawSub TenScreenLiveParityCm.block).seq (Draw.Block.choose retained appended halt)

@[expose] def privateStream (rs : List TenScreenPrivateParityCm.Row) :=
  batch CorrectedPrivateSurveyCm.input (rs.map Sum.inl)

variable {N k : ℕ}

@[expose] def output (windows : Fin 10 → Window) (slotData : T) (flag : Bool)
    (rs : List TenScreenPrivateParityCm.Row) :=
  bank (TenScreenLiveSlotCm.bank (TreeIO.state slotData flag)
    (TreeIO.tape (windowsTree (List.ofFn windows))) []) (privateStream rs).reverse

@[expose] def committed (windows : Fin 10 → Window) (rs : List TenScreenPrivateParityCm.Row) :=
  bank (TenScreenLiveSlotCm.bank (Pair.setup [] [] [] [.bit true])
    (TreeIO.tape (windowsTree (List.ofFn windows))) []) (privateStream rs).reverse

private theorem write (windows : Fin 10 → Window) (rs : List TenScreenPrivateParityCm.Row)
    (r : TenScreenPrivateParityCm.Row) :
    (Draw.Block.choose retained appended halt).Exec (output windows (TenScreenPrivateParityCm.result r) true rs)
      (committed windows (rs ++ [r])) [] (TreeIO.width (TenScreenPrivateParityCm.result r) + 7 + 2) := by
  have a := ledgerLink.subrun (PrivateRowChronologyCm.append_private rs r)
    (m := output windows (TenScreenPrivateParityCm.result r) true rs)
    (s := committed windows (rs ++ [r]))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((i | b) | u) h
      · cases i <;> first | rfl | cases h
      · cases b <;> rfl
      · cases u
        cases h)
  exact Draw.Block.choose_yes (cond := retained) rfl a.draw

theorem accept (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (r : PrivateChronological.Row N) (endpoint : BitTape.Private.Endpoint.result I J = .accepted r)
    (positive : 0 < r.endpoint.a) (fits : r.endpoint.a ≤ N) (windows : Fin 10 → Window)
    {coins middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, middle))
    (s : State r.endpoint.a)
    (report : scan rh grh N (List.ofFn windows) (initial r.endpoint.a positive) middle = some (some s, tail))
    (d : ℕ) (columnFit : ∀ e ∈ TenScreenPrivateParityCm.entries s.factors, e.1.code.size ≤ d)
    (rs : List TenScreenPrivateParityCm.Row) :
    ∃ used work, coins = used ++ tail ∧
      block.Exec (bank (TenScreenLiveSlotCm.boot ctx I caps h b counts windows) (privateStream rs).reverse)
        (committed windows (rs ++ [TenScreenLiveParityCm.row r s])) used work := by
  obtain ⟨used, work, suffix, reached⟩ := TenScreenLiveParityCm.accepted rh grh odd installed ctx key
    I J caps h b counts eligible r endpoint positive fits windows margin sample report d
      (fun v hv => (Option.some.inj hv) ▸ columnFit)
  let q := TenScreenLiveParityCm.row r s
  have init := slotLink.drawRun reached
    (m := bank (TenScreenLiveSlotCm.boot ctx I caps h b counts windows) (privateStream rs).reverse)
    (s := output windows (TenScreenPrivateParityCm.result q) true rs)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) e <;> first | rfl | cases e)
  have full := init.seq (write windows rs q)
  exact ⟨used, _, suffix, by simpa only [block, List.append_nil] using full⟩

end ChronologicalPrivateSlotCm

#print axioms ChronologicalPrivateSlotCm.accept
