/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RelaxedDispatchCm

@[expose] public section

/-! Read the accepted coefficient closure directly from the resident
wide key. The rational cutoff stays on its separate reached slot. -/
noncomputable section
namespace WideDirectCoefficientCm

open BitTape BitXCode BitYCost
open RelaxedDispatchCm (Mount)
open AuxiliaryExecutedFrame (Mode)
open BitAuxiliaryNumberSchedule (Frame)

def code : T := .pair T.arg.snd.fst.fst.fst.fst .nil

structure Ready {N : ℕ} (c : Mount N) (W : ℕ) : Prop where
  sized : c.field.Bound W
  childLabels : 3*N.size+1≤W
  closure : c.source.key=c.field.code

theorem read {N W : ℕ} {c : Mount N} (h : Ready c W) (m : Mode) (rows : List Frame) :
    Call code (c.field.resume m rows) c.field.code (c.span W) := by
  have fee : 7≤c.span W := by
    unfold Mount.span BitTape.Public.Field.span
    omega
  apply Call.body
  rw [←h.closure]
  exact Within.arg.right.left.left.left.left.mono fee

end WideDirectCoefficientCm

#print axioms WideDirectCoefficientCm.read
