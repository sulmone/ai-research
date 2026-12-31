/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryDemandSurveyCm
public import BitTapePackWalk
import all BitTapePackWalk

public section

/-! Read one success cell per original numbered Main outcome. Exhaustion
and proper-factor outcomes cannot enter the signed sparse prefix. -/
noncomputable section
namespace MainOutcomeBitsCm

open BitTape BitXCode BitYCost BitTape.Packing
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open TreeIO (width)

set_option maxRecDepth 26000
set_option maxHeartbeats 1800000

@[expose] def successful {N : ℕ} : Outcome N Records → Bool
  | .row _ => true
  | _ => false

@[expose] def flags {N : ℕ} (rs : List (Record N)) := rs.map (fun r => successful r.2)

private def test : T :=
  let tag := T.arg.fst.fst.snd.fst
  .branch tag (.literal (.bit false)) (.branch tag.snd (.literal (.bit true)) (.literal (.bit false)))

private def body : T :=
  let cell := test.mk (.literal .nil)
  (T.mk cell T.arg.snd).mk (.literal (.bit false))

def program : T := .pair body .nil
def block := Walk.block program

theorem decided {N : ℕ} (lo hi : ℕ) (r : Record N) (ctx : T) :
    Call program (.pair (mainFrame lo hi r) ctx)
      (.pair (.pair (Walk.cells [.bit (successful r.2)]) ctx) (.bit false)) 30 := by
  apply Call.body
  let env := TreeIO.frame body (.pair (mainFrame lo hi r) ctx) .nil
  have arg : Within .arg env (.pair (mainFrame lo hi r) ctx) 2 := .arg
  rcases r with ⟨i, o⟩
  cases o with
  | failed =>
    have tag : Within T.arg.fst.fst.snd.fst env (.tag 0) 6 := arg.left.left.right.left
    exact (((tag.no (b:=T.branch T.arg.fst.fst.snd.fst.snd (.literal (.bit true)) (.literal (.bit false)))
      (Within.literal (y:=.bit false))).mk Within.literal).mk arg.right |>.mk Within.literal).mono (by decide)
  | factor n checked =>
    have tag : Within T.arg.fst.fst.snd.fst env (.tag 2) 6 := arg.left.left.right.left
    have live := tag.yes (a:=.literal (.bit false))
      (tag.snd.yes (a:=.literal (.bit true)) (Within.literal (y:=.bit false)))
    exact (((live.mk Within.literal).mk arg.right).mk Within.literal).mono (by decide)
  | row rs =>
    have tag : Within T.arg.fst.fst.snd.fst env (.tag 1) 6 := arg.left.left.right.left
    have live := tag.yes (a:=.literal (.bit false))
      (tag.snd.no (b:=.literal (.bit false)) (Within.literal (y:=.bit true)))
    exact (((live.mk Within.literal).mk arg.right).mk Within.literal).mono (by decide)

theorem exec {N : ℕ} (lo hi M : ℕ) (rs : List (Record N))
    (time : 30≤M) (fits : ∀ r ∈ rs, width (mainFrame lo hi r) ≤ M) :
    block.Exec (Walk.place (batch (mainFrame lo hi) rs) .nil []) (Walk.place (bits (flags rs)) .nil [])
      (Walk.price program M rs.length) := by
  apply Walk.Rounds.exec
  induction rs with
  | nil => exact Walk.Rounds.stop _
  | cons r rs ih =>
    have a : Walk.Step program M (mainFrame lo hi r) .nil [.bit (successful r.2)] .nil :=
      ⟨30, decided lo hi r .nil, time, fits r List.mem_cons_self, by simp [TreeIO.nil_width]; omega,
        by simp [TreeIO.nil_width]; omega, by simp; omega⟩
    have all := Walk.Rounds.step a (ih (fun r h => fits r (List.mem_cons_of_mem _ h)))
    simpa only [batch, List.flatMap_cons, flags, bits, List.map_cons, List.singleton_append,
      List.length_cons] using all

end MainOutcomeBitsCm

#print axioms MainOutcomeBitsCm.exec
