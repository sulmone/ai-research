/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryDemandSurveyCm
public import ScheduledPrivateDivisorReturnCm

public section

/-! Scan the actual numbered Main outcome frames for the first proper
factor, retaining a packet accepted by the existing Compact return. -/
noncomputable section
namespace MainFactorPickCm

open BitTape BitXCode BitYCost BitTape.Packing
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame)
open TreeIO (width)
open BitTape.Private.Capture.Slot (discovered)

set_option maxRecDepth 31000
set_option maxHeartbeats 3200000

abbrev Proper (N : ℕ) := {d : ℕ // 1<d ∧ d<N ∧ d∣N}

@[expose] def pick {N : ℕ} (r : Record N) : Option (Proper N) :=
  match r.2 with
  | .factor d h => some ⟨d,h⟩
  | _ => none

@[expose] def first {N : ℕ} (rs : List (Record N)) := rs.findSome? pick
@[expose] def saved {N : ℕ} (d : Option (Proper N)) : T := d.elim .nil (fun k => discovered .nil k.val)

private def outcome := T.arg.fst.fst.snd
private def tag := outcome.fst
private def found := (T.literal (.tag 2)).mk (outcome.snd.mk (.literal .nil))
private def fresh : T := .branch tag (.literal .nil) (.branch tag.snd (.literal .nil) found)
private def body : T :=
  ((T.literal .nil).mk (.branch T.arg.snd fresh T.arg.snd)).mk (.literal (.bit false))

def program : T := .pair body .nil
def block := Walk.block program

private theorem first_frame {N : ℕ} (lo hi : ℕ) (r : Record N) :
    Within fresh (TreeIO.frame body (.pair (mainFrame lo hi r) .nil) .nil) (saved (pick r)) 30 := by
  let env := TreeIO.frame body (.pair (mainFrame lo hi r) .nil) .nil
  have x : Within .arg env (.pair (mainFrame lo hi r) .nil) 2 := .arg
  rcases r with ⟨i,o⟩
  cases o with
  | failed =>
    have t : Within tag env (.tag 0) 6 := x.left.left.right.left
    exact (t.no (b:=.branch tag.snd (.literal .nil) found) Within.literal).mono (by decide)
  | row rs =>
    have t : Within tag env (.tag 1) 6 := x.left.left.right.left
    exact (t.yes (a:=.literal .nil) (t.snd.no (b:=found) Within.literal)).mono (by decide)
  | factor d proper =>
    have t : Within tag env (.tag 2) 6 := x.left.left.right.left
    have n : Within outcome.snd env (num d) 6 := x.left.left.right.right
    have v := (Within.literal (y:=T.tag 2)).mk (n.mk (Within.literal (y:=T.nil)))
    exact (t.yes (a:=.literal .nil) (t.snd.yes (a:=.literal .nil) v)).mono (by decide)

theorem counted {N : ℕ} (lo hi : ℕ) (r : Record N) (old : Option (Proper N)) :
    Call program (.pair (mainFrame lo hi r) (saved old))
      (.pair (.pair .nil (saved (old.or (pick r)))) (.bit false)) 45 := by
  apply Call.body
  cases old with
  | none =>
    have next := Within.arg.right.no (first_frame lo hi r) (b:=T.arg.snd)
    exact ((Within.literal.mk next).mk Within.literal).mono (by decide)
  | some d =>
    have x : Within .arg (TreeIO.frame body (.pair (mainFrame lo hi r) (saved (some d))) .nil)
        (.pair (mainFrame lo hi r) (saved (some d))) 2 := .arg
    have next := x.right.yes (a:=fresh) x.right
    exact ((Within.literal.mk next).mk Within.literal).mono (by decide)

@[expose] def Fits {N : ℕ} (lo hi M : ℕ) (rs : List (Record N)) :=
  45≤M ∧ ∀ r∈rs, width (mainFrame lo hi r)≤M ∧ width (saved (pick r))≤M

private theorem rounds {N : ℕ} (lo hi M : ℕ) (rs : List (Record N)) (old : Option (Proper N))
    (fits : Fits lo hi M rs) (oldFits : width (saved old)≤M) :
    Walk.Rounds program M (batch (mainFrame lo hi) rs) (saved old) [] (saved (old.or (first rs))) rs.length := by
  induction rs generalizing old with
  | nil => cases old <;> exact Walk.Rounds.stop _
  | cons r rs ih =>
    have room : width (saved (old.or (pick r)))≤M := by
      cases old with
      | none => exact (fits.2 r List.mem_cons_self).2
      | some d => exact oldFits
    have one : Walk.Step program M (mainFrame lo hi r) (saved old) [] (saved (old.or (pick r))) :=
      ⟨45,counted lo hi r old,fits.1,(fits.2 r List.mem_cons_self).1,oldFits,room,Nat.zero_le _⟩
    have tail := ih (old.or (pick r)) ⟨fits.1,fun q h => fits.2 q (List.mem_cons_of_mem _ h)⟩ room
    have assoc : (old.or (pick r)).or (first rs) = old.or (first (r::rs)) := by
      cases old with
      | none => cases h : pick r <;> simp [first, List.findSome?, h]
      | some d => rfl
    simpa only [assoc,batch,List.flatMap_cons,List.nil_append,List.length_cons] using Walk.Rounds.step one tail

theorem scanned {N : ℕ} (lo hi M : ℕ) (rs : List (Record N)) (fits : Fits lo hi M rs) :
    block.Exec (Walk.place (batch (mainFrame lo hi) rs) .nil []) (Walk.place [] (saved (first rs)) [])
      (Walk.price program M rs.length) :=
  (rounds lo hi M rs (none : Option (Proper N)) fits (by change 1≤M; exact le_trans (by decide) fits.1)).exec

end MainFactorPickCm

#print axioms MainFactorPickCm.scanned
