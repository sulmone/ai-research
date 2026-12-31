/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MixedProbeBooksCm
public import BitYFlagAccess
import all BitYFlagAccess

public section

/-! A canonical field slot calls the matching reached family accessor.
The compact probe book is already in canonical slot order. -/
noncomputable section
namespace MixedFamilyRouteCm

open BitTape BitXCode BitYCost
open NativeMixedLedger (FieldSlot slotID Family)
open BitYFamily (slot)

set_option maxRecDepth 35000
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 80000

inductive Origin (k : ℕ) where
  | main
  | wide
  | narrow (slot : FieldSlot k)

@[expose] def origin {k : ℕ} : FieldSlot (k+2) → Origin k
  | none => .main
  | some i => Fin.cases .wide (fun j=>Fin.cases (.narrow none) (fun r=>.narrow (some r)) j) i

@[expose] def routeFee (k C : ℕ) := C + 45*(k+2).size + 65

private def previous : T := .app predCode T.arg.fst
private def narrowArg : T :=
  .branch previous (.literal .nil) (.mk (.app predCode previous) (.literal .nil))

private def dispatch : T :=
  .branch .arg (.app T.outer.fst (.literal .nil))
    (.branch T.arg.fst (.app T.outer.snd.fst (.literal .nil))
      (.app T.outer.snd.snd narrowArg))

def route (main wide narrow : T) := T.pair dispatch (.pair main (.pair wide narrow))

private theorem predecessor {ρ x : T} {n cost : ℕ} (ran : Within x ρ (num n) cost) :
    Within (.app predCode x) ρ (num (n-1)) (cost+15*n.size+6) := by
  obtain ⟨_,now,proved⟩ := ran
  obtain ⟨_,debit,back⟩ := BitYArithmetic.pred_counted proved
  exact ⟨_,by omega,back⟩

theorem routed {k C : ℕ} (main wide narrow z : T) (i : FieldSlot (k+2))
    (source : match origin i with
      | .main => Call main .nil z C
      | .wide => Call wide .nil z C
      | .narrow j => Call narrow (slot j) z C) :
    Call (route main wide narrow) (slot i) z (routeFee k C) := by
  apply Call.body
  cases i with
  | none =>
    exact (Within.no Within.arg (source.run Within.outer.left Within.literal)).mono (by unfold routeFee; omega)
  | some i =>
    refine Fin.cases ?_ (fun j=>?_ ) i source
    · intro source
      have x : Within .arg (.pair (slot (some (0 : Fin (k+2)))) (route main wide narrow))
          (.pair .nil .nil) 2 := Within.arg
      exact (x.yes (x.left.no (source.run Within.outer.right.left Within.literal))).mono (by unfold routeFee; omega)
    · intro source
      refine Fin.cases ?_ (fun j=>?_ ) j source
      · intro source
        let ρ := T.pair (slot (some ((0 : Fin (k+1)).succ))) (route main wide narrow)
        have x : Within .arg ρ (.pair (num 1) .nil) 2 := Within.arg
        have one : Within T.arg.fst ρ (.pair (.bit true) .nil) 3 := x.left
        have pre : Within previous ρ .nil 24 := by
          simpa [previous] using predecessor x.left
        have renumbered : Within narrowArg ρ .nil 26 := pre.no Within.literal
        exact (x.yes (one.yes (source.run Within.outer.right.right renumbered))).mono (by unfold routeFee; omega)
      · intro source
        let ρ := T.pair (slot (some j.succ.succ)) (route main wide narrow)
        have x : Within .arg ρ (.pair (num (j.val+2)) .nil) 2 := Within.arg
        have size := Nat.size_le_size (show j.val+2≤k+2 by omega)
        have smaller := Nat.size_le_size (show j.val+1≤k+2 by omega)
        have pre : Within previous ρ (num (j.val+1)) (3+15*(j.val+2).size+6) := by
          simpa [previous,Nat.add_sub_assoc] using predecessor x.left
        have twice : Within (.app predCode previous) ρ (num j.val)
            (3+15*(j.val+2).size+6+15*(j.val+1).size+6) := by
          simpa using predecessor pre
        have rename : Within narrowArg ρ (slot (some j)) _ :=
          pre.positive (Nat.succ_pos j.val) (twice.mk Within.literal)
        have found := source.run (ρ:=ρ) Within.outer.right.right rename
        exact (x.yes (x.left.positive (by omega : 0 < j.val+2) found)).mono (by unfold routeFee; omega)

@[expose] def mix (main : Family N 0) (wide : Family N 0) (narrow : Family N k) : Family N (k+2) where
  level i := match origin i with
    | .main=>main.level none | .wide=>wide.level none | .narrow j=>narrow.level j
  proposal i := match origin i with
    | .main=>main.proposal none | .wide=>wide.proposal none | .narrow j=>narrow.proposal j
  bad i := match origin i with
    | .main=>main.bad none | .wide=>wide.bad none | .narrow j=>narrow.bad j
  probeCount i := match origin i with
    | .main=>main.probeCount none | .wide=>wide.probeCount none | .narrow j=>narrow.probeCount j
  probes i := match origin i with
    | .main=>main.probes none | .wide=>wide.probes none | .narrow j=>narrow.probes j

@[expose] def input (main wide narrow probes : T) := T.pair main (.pair wide (.pair narrow probes))

def output (main wide narrow probes : T) :=
  T.pair (route main.left wide.left narrow.left)
    (.pair (route main.right.left wide.right.left narrow.right.left)
      (.pair (route main.right.right.left wide.right.right.left narrow.right.right.left)
        (.pair (route main.right.right.right.left wide.right.right.right.left narrow.right.right.right.left)
          (.pair probes.left.left .nil))))

private def routeExpr (a b c : T) := (T.literal dispatch).mk (a.mk (b.mk c))

private def body : T :=
  let a := T.arg.fst
  let b := T.arg.snd.fst
  let c := T.arg.snd.snd.fst
  let d := T.arg.snd.snd.snd.fst.fst
  let level := routeExpr a.fst b.fst c.fst
  let proposal := routeExpr a.snd.fst b.snd.fst c.snd.fst
  let bad := routeExpr a.snd.snd.fst b.snd.snd.fst c.snd.snd.fst
  let count := routeExpr a.snd.snd.snd.fst b.snd.snd.snd.fst c.snd.snd.snd.fst
  (level.mk (proposal.mk (bad.mk (count.mk (d.mk (.literal .nil)))))).mk (.literal (.bit true))

def program := T.pair body .nil
def block := TreeIO.body program

private theorem route_counted {ρ a b c u v w : T} {A B C : ℕ}
    (x : Within a ρ u A) (y : Within b ρ v B) (z : Within c ρ w C) :
    Within (routeExpr a b c) ρ (route u v w) (A+B+C+4) := by
  exact (Within.literal.mk (x.mk (y.mk z))).mono (by omega)

theorem counted (main wide narrow probes : T) :
    Call program (input main wide narrow probes) (.pair (output main wide narrow probes) (.bit true)) 140 := by
  apply Call.body
  let ρ := TreeIO.frame body (input main wide narrow probes) .nil
  have x : Within .arg ρ (input main wide narrow probes) 2 := Within.arg
  have a := x.left
  have b := x.right.left
  have c := x.right.right.left
  have d := x.right.right.right.fst.fst
  have level := route_counted a.fst b.fst c.fst
  have proposal := route_counted a.snd.fst b.snd.fst c.snd.fst
  have bad := route_counted a.snd.snd.fst b.snd.snd.fst c.snd.snd.fst
  have count := route_counted a.snd.snd.snd.fst b.snd.snd.snd.fst c.snd.snd.snd.fst
  exact ((level.mk (proposal.mk (bad.mk (count.mk (d.mk Within.literal))))).mk Within.literal).mono
    (by decide)

theorem mounted (main wide narrow probes : T) :
    block.Exec (TreeIO.state (input main wide narrow probes) true)
      (TreeIO.state (output main wide narrow probes) true)
      (TreeIO.bill program (input main wide narrow probes) (output main wide narrow probes) true 140) :=
  TreeIO.one (counted main wide narrow probes)

end MixedFamilyRouteCm

#print axioms MixedFamilyRouteCm.routed

#print axioms MixedFamilyRouteCm.mounted
