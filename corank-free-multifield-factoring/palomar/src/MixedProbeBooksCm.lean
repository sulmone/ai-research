/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCompactProbeMount

public section

/-! Combine the reached Main, wide, and narrow probe books. Main is
slot 0, wide is slot 1, and narrow slots begin at 2. -/
noncomputable section
namespace MixedProbeBooksCm

open BitTape BitXCode BitYCost
open BitTape.Probe.Cache (bank choose cons dispatch vec read_bank)
open NativeMixedLedger (FieldSlot)
open BitYFamily (slot)
open BitYProbeCount (access)
open TreeIO (state)

set_option maxRecDepth 24000
set_option maxHeartbeats 2700000

@[expose] def order (main wide first : T) (tail : Fin m → T) : FieldSlot (m+2) → T
  | none => main
  | some i => Fin.cases wide (Fin.cases first tail) i

@[expose] def input (main wide auxiliary : T) := T.pair main (.pair wide auxiliary)

@[expose] def packet (book : T) := T.pair (.pair book .nil) .nil

@[expose] def merged (main wide auxiliary : T) : T :=
  let a := main.left.left
  let b := wide.left.left
  let c := auxiliary.left.left
  packet (.pair choose (.pair a.right.left (cons b.right.left (cons c.right.left c.right.right))))

private def body : T :=
  let a := T.arg.fst.fst.fst
  let b := T.arg.snd.fst.fst.fst
  let c := T.arg.snd.snd.fst.fst
  let narrow := (T.literal dispatch).mk (c.snd.fst.mk c.snd.snd)
  let wide := (T.literal dispatch).mk (b.snd.fst.mk narrow)
  let book := (T.literal choose).mk (a.snd.fst.mk wide)
  let made := (book.mk (.literal .nil)).mk (.literal .nil)
  made.mk (.literal (.bit true))

def program := T.pair body .nil
def block := TreeIO.body program

theorem counted (main wide auxiliary : T) :
    Call program (input main wide auxiliary) (.pair (merged main wide auxiliary) (.bit true)) 64 := by
  apply Call.body
  let ρ := TreeIO.frame body (input main wide auxiliary) .nil
  have x : Within .arg ρ (input main wide auxiliary) 2 := Within.arg
  have a := x.left.fst.fst
  have b := x.right.left.fst.fst
  have c := x.right.right.fst.fst
  have narrow := (Within.literal (y := dispatch)).mk (c.snd.fst.mk c.snd.snd)
  have wideVector := (Within.literal (y := dispatch)).mk (b.snd.fst.mk narrow)
  have book := (Within.literal (y := choose)).mk (a.snd.fst.mk wideVector)
  exact (((book.mk Within.literal).mk Within.literal).mk Within.literal).mono (by decide)

theorem produce (main wide auxiliary : T) :
    block.Exec (state (input main wide auxiliary) true) (state (merged main wide auxiliary) true)
      (TreeIO.bill program (input main wide auxiliary) (merged main wide auxiliary) true 64) :=
  TreeIO.one (counted main wide auxiliary)

theorem exact (main wide first : T) (tail : Fin m → T) :
    merged (packet (bank (m := 0) (fun _ => main)))
      (packet (bank (m := 0) (fun _ => wide)))
      (packet (bank fun i => i.elim first tail)) = packet (bank (order main wide first tail)) := by
  have vectors : vec (fun i : Fin (m+2) => order main wide first tail (some i)) =
      cons wide (cons first (vec tail)) := by
    change (List.ofFn (Fin.cases wide (Fin.cases first tail))).foldr cons .nil = _
    rw [List.ofFn_succ, List.ofFn_succ]
    rfl
  change packet (.pair choose (.pair main (cons wide (cons first (vec tail))))) =
    packet (.pair choose (.pair main (vec (fun i => order main wide first tail (some i)))))
  rw [vectors]

theorem lookup (main wide first : T) (tail : Fin m → T) (i : FieldSlot (m+2)) :
    Call (merged (packet (bank (m := 0) (fun _ => main)))
      (packet (bank (m := 0) (fun _ => wide))) (packet (bank fun j => j.elim first tail))).left.left
      (slot i) (order main wide first tail i) (access (m+2)+15) := by
  rw [exact]
  exact read_bank (order main wide first tail) i

end MixedProbeBooksCm

#print axioms MixedProbeBooksCm.produce
#print axioms MixedProbeBooksCm.lookup
