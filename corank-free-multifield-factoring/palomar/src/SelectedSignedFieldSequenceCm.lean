/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SelectedSignedFieldPacketCm

public section

/-! Iterate one fixed signed field compiler over reached field jobs.
The loader supplies raw signed rows and the reached probe recipe;
each lap constructs its words and packet before the next job. -/
noncomputable section
namespace SelectedSignedFieldSequenceCm

open BitTape
open SelectedExpandedFieldCm (SignedRow)
open SelectedSignedFieldPacketCm (Recipe)

set_option maxHeartbeats 1400000
set_option maxRecDepth 28000

abbrev Field := SelectedSignedFieldPacketCm.Tape
abbrev Tape := Field ⊕ Unit

@[expose] def bank (field : Store Field Cell) (jobs : List Cell) : Store Tape Cell :=
  Sum.elim field (fun _ => jobs)

@[expose] def jobsAt : Tape := .inr ()
@[expose] def packetAt : Tape := .inl SelectedSignedFieldPacketCm.packetAt

private def fieldLink : Link Field Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (_|_) i h <;> cases h
    rfl

def lap (loader : Block Tape) := loader.seq (fieldLink.subcall SelectedSignedFieldPacketCm.block)
def block (loader : Block Tape) := (lap loader).loop jobsAt

@[expose] def packets {N : ℕ} (rs : List (Recipe N)) (rows : List SignedRow) (reply : Pick.Answer) :=
  rs.reverse.map (fun r => r.packet rows reply)

inductive Schedule {N : ℕ} (loader : Block Tape) (rows : List SignedRow)
    (A w : ℕ) (reply : Pick.Answer) :
    List (Recipe N) → Store Tape Cell → Store Tape Cell → List Cell → ℕ → Prop
  | stop {s : Store Tape Cell} {tail : List Cell} :
      s jobsAt = [] → s packetAt = tail → Schedule loader rows A w reply [] s s tail 1
  | next {r : Recipe N} {rs : List (Recipe N)} {s t : Store Tape Cell}
      {tail pending : List Cell} {loadWork laterWork : ℕ} {out : Store Field Cell} :
      s jobsAt ≠ [] →
      loader.Exec s (bank (SelectedSignedFieldPacketCm.start r rows w reply tail) pending) loadWork →
      SelectedSignedFieldPacketCm.block.Exec (SelectedSignedFieldPacketCm.start r rows w reply tail)
        out (SelectedSignedFieldPacketCm.price r rows A w reply) →
      out SelectedSignedFieldPacketCm.packetAt = (r.packet rows reply).entry ++ tail →
      Schedule loader rows A w reply rs (bank out pending) t ((r.packet rows reply).entry ++ tail) laterWork →
      Schedule loader rows A w reply (r::rs) s t tail
        (loadWork+1+SelectedSignedFieldPacketCm.price r rows A w reply+2+laterWork)

theorem step {N : ℕ} {loader : Block Tape} {rows : List SignedRow} {A w : ℕ} {reply : Pick.Answer}
    {r : Recipe N} {s : Store Tape Cell} {pending tail : List Cell} {loadWork : ℕ}
    (loaded : loader.Exec s (bank (SelectedSignedFieldPacketCm.start r rows w reply tail) pending) loadWork) :
    ∃ out, (lap loader).Exec s (bank out pending) (loadWork+1+SelectedSignedFieldPacketCm.price r rows A w reply) ∧
      out SelectedSignedFieldPacketCm.packetAt = (r.packet rows reply).entry ++ tail := by
  obtain ⟨out, packed, exact⟩ := SelectedSignedFieldPacketCm.exec r rows A w reply tail
  have built := fieldLink.subrun packed (m := bank (SelectedSignedFieldPacketCm.start r rows w reply tail) pending)
    (s := bank out pending) (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  exact ⟨out, loaded.seq built, exact⟩

theorem exec {N : ℕ} {loader : Block Tape} {rows : List SignedRow} {A w : ℕ} {reply : Pick.Answer}
    {rs : List (Recipe N)} {s t : Store Tape Cell} {tail : List Cell} {cost : ℕ}
    (trace : Schedule loader rows A w reply rs s t tail cost) :
    (block loader).Exec s t cost ∧
      t packetAt = MultiFieldFoldCm.stream (packets rs rows reply) ++ tail := by
  induction trace with
  | stop empty exact => exact ⟨Block.exit (lap loader) empty, exact⟩
  | @next r rs s t tail pending loadWork laterWork out active load pack formed rest ih =>
    have lifted := fieldLink.subrun pack
      (m := bank (SelectedSignedFieldPacketCm.start r rows w reply tail) pending) (s := bank out pending)
      (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) h <;> first | rfl | cases h)
    refine ⟨(load.seq lifted).iter active ih.1, ?_⟩
    simpa only [packets, List.reverse_cons, List.map_append, List.map_singleton,
      MultiFieldFoldCm.stream, List.flatMap_append, List.flatMap_singleton, List.append_assoc] using ih.2

end SelectedSignedFieldSequenceCm

#print axioms SelectedSignedFieldSequenceCm.exec
