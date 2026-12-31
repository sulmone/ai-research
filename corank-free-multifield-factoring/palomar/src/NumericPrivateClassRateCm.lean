/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateClassCallCm
public import BitTapeTreeCubic
import all BitTapeTreeCubic

@[expose] public section

/-! The actual class draw and its stopped tape call are subexponential
in the modulus when the raw-array horizon has subexponential bit width. -/
noncomputable section
namespace NumericPrivateClassRateCm

open BitTape BitXCode Filter BitYBackend
open KalaiOuterAcceptance (scale)
open BitPrivateCachedOutput (drawLimits)

set_option maxRecDepth 33000
set_option maxHeartbeats 6500000

variable {X : ℕ → Type} {raw : Cost X}

private theorem setup_rate (width : Rate 0 (fun N x => (raw N x).size)) :
    Rate 0 (fun N x => BitYLocal.setupFee N (drawLimits N (raw N x))) := by
  have c := Rate.c (X := X)
  have r := BitYCarried.span_rate (BitYPrivate.class_scale_rate (X := X))
  have w := BitYLocal.width_rate (X := X)
  have o := BitYLocal.OddPrime.fee_rate w (BitYPrivate.draw_block_rate width) (BitYPrivate.draw_trial_rate width)
  have h := (((o.add (BitYLocal.Two.build_rate w)).add (BitYLocal.unit_rate w)).add (c 180)).add (c 1400)
  exact ((r.left h).add (c 500)).add (c 100)

private theorem exact_rate (width : Rate 0 (fun N x => (raw N x).size)) :
    Rate 0 (fun N x => BitYExact.cost N (drawLimits N (raw N x))) := by
  have c := Rate.c (X := X)
  have w := (c 3).add ((c 2).left (BitYCarried.span_rate BitYPrivate.class_scale_rate))
  have b := BitYPrivate.draw_block_rate width
  have h := (w.left (((c 15).left w.size).add (c 50))).add (c 11)
  have v := (h.add (BitYClassLabel.root_rate w)).add ((c 300).left w)
  have u := ((v.add ((c 100).left b)).add ((c 20).left (b.left w))).add (c 3000)
  exact ((b.left u).add ((c 15).left b)).add (c 550)

private theorem pick_rate (width : Rate 0 (fun N x => (raw N x).size)) :
    Rate 0 (fun N x => BitYPick.price N (drawLimits N (raw N x)) (BitYLocal.selectFee N)) := by
  have c := Rate.c (X := X)
  have w := BitYCarried.span_rate (BitYPrivate.class_scale_rate (X := X))
  have b := BitYPrivate.draw_block_rate width
  have h := (w.left (((c 15).left w.size).add (c 50))).add (c 11)
  have v := (h.add (BitYClassLabel.root_rate w)).add ((c 300).left w)
  have u := ((v.add ((c 100).left b)).add ((c 20).left (b.left w))).add (c 3000)
  have z := ((b.left u).add ((c 15).left b)).add (c 550)
  have j := ((z.add BitYLocal.selectFee_rate).add ((c 38).left w)).add (c 1700)
  exact ((w.left j).add (c 600)).add (c 100)

private theorem proposal_rate (width : Rate 0 (fun N x => (raw N x).size)) :
    Rate 0 (fun N x => BitYClassProposal.cost N (drawLimits N (raw N x))) := by
  have c := Rate.c (X := X)
  have n := Rate.bits (X := X)
  have w : Rate (X := X) 0 (fun N _ => (4*N).size) :=
    ((c (Nat.size 4)).add n).mono (Eventually.of_forall fun N _ => BitYArithmetic.size_mul 4 N)
  have r : Rate (X := X) 0 (fun N _ => (KalaiClassLaw.cap N).size) :=
    w.mono (Eventually.of_forall fun N _ => Nat.size_le_size (Nat.sqrt_le_self _))
  have d := (((BitYClassLabel.root_rate w).add (BitYClassLabel.root_rate r)).add ((c 250).left n)).add ((c 30).left r)
  have t := BitYClassLabel.count_rate (X := X)
  have a := t.left (((c 15).left t.size).add (c 30))
  have h := BitYClassLabel.index_rate (m := fun N (_ : X N) =>
    (KalaiBinaryClassCursor.rectangles (scale N)).length) t.size (BitYPrivate.draw_block_rate width)
  exact ((d.add BitYClassLabel.setup_rate).add ((h.add a).add (c 500))).add (c 1200)

private theorem budget_rate {f : Cost X} (width : Rate 0 (fun N x => (raw N x).size)) (r : Rate 0 f) :
    Rate 0 (fun N x => BitYBandBudget.budget N (drawLimits N (raw N x)) (f N x)) := by
  have c := Rate.c (X := X)
  have w := (BitYPrivate.class_scale_rate (X := X)).add (c 1)
  have b := BitYPrivate.draw_block_rate width
  have fcost := (BitYRetain.max_rate BitYPrivate.class_scale_rate b (BitYPrivate.draw_chain_rate width)).add (c 30)
  have p := BitYBandBudget.p_rate (X := X)
  have K := ((((fcost.add p).add p).add ((c 1000).left w)).add (c 1800))
  have t := BitYPrivate.draw_inner_rate width
  have d := K.add ((c 30).left t.size)
  have draw := (c 50).add ((d.add (c 700)).add ((t.left (d.add (c 1100))).add (c 50)))
  have powWidth : Rate (X := X) 0 (fun N _ => (2^(scale N+1) : ℕ).size) := by
    simp only [Nat.size_pow]
    exact w.add (c 1)
  have pick := (((BitYRetain.draws (A := fun N _ => 2^(scale N+1)) powWidth b).add p).add ((c 15).left w)).add (c 200)
  let join := fun {g h : Cost X} (u : Rate 0 g) (v : Rate 0 h) =>
    (((u.add v).add v).add (c 400))
  have subtotal := join draw (join draw (join draw (join pick r)))
  exact (subtotal.add subtotal).add (c 90)

theorem visits_rate (width : Rate 0 (fun N x => (raw N x).size)) :
    Rate 0 (fun N x => NumericPrivateDrawCm.visits (raw N x) N) := by
  have c := Rate.c (X := X)
  have roots := BitYLast.Private.four_rate (setup_rate width) (exact_rate width) (pick_rate width) BitYFilter.price_rate
  have product := BitYRetainProduct.productFee_rate ((BitYPrivate.class_scale_rate (X := X)).add (c 2))
  have kernel := BitYCarried.kernelFee_rate (BitYCarried.entryFee_rate roots)
  have box := budget_rate width ((kernel.add (c 200)).add product)
  have one := box.add (proposal_rate width)
  have outer := BitYPrivate.draw_outer_rate width
  have cap := (c 30).left outer.size
  have limits := (((Rate.bits.add width).add (c 2)).pow (BitYSeed.exp BitYPrivate.draw_limits_fast))
  have prepare := (((limits.add one).add cap).add (c 950))
  have retry := (outer.left ((one.add cap).add (c 1100))).add (c 50)
  exact (prepare.add retry).add (c 20)

theorem horizon_rate (width : Rate 0 (fun N x => (raw N x).size)) :
    Rate 0 (fun N x => NumericPrivateClassCm.horizon (raw N x) N) := by
  have c := Rate.c (X := X)
  have k := BitYPrivate.class_scale_rate (X := X)
  have r := BitYPrivate.class_precision_rate width
  have chain := ((((c 2).left (k.add (c 2))).add r).left ((c 2).left ((c 2).add (k.add (c 2)))))
  have inner := (((c 4).left (r.add (c 1))).left ((k.add (c 2)).pow 4))
  have outer := (((c 896).left (r.add (c 1))).left ((k.add (c 1)).pow 3))
  have labels := (k.add (c 1)).pow 2
  have rectangle := ((c 3).left inner).left ((chain.add (c 1)).left (k.add (c 1)))
  have roots := (k.pow 2).left (r.add (c 1))
  have term := ((((labels.add rectangle).add (k.add (c 1))).add roots).add ((c 4).left k)).add (c 2)
  have poly := (outer.left ((chain.add (c 1)).add r)).left term
  apply poly.mono
  exact Eventually.of_forall fun N x => by
    simpa only [NumericPrivateClassCm.horizon,NumericPrivateDrawCm.limits,drawLimits,
      BoundedClassWord.polynomial,Nat.mul_assoc] using
      (BoundedClassWord.budget (scale N) (BoundedClassVector.precisionBits (scale N) (raw N x+1)))

private theorem header_width (N raw : ℕ) :
    TreeIO.width (NumericPrivateClassCm.header raw N) ≤ 4*(N.size+raw.size+BitXUncut.margin N)+5 := by
  have h := Genus.width_num N
  have f := Genus.width_num raw
  have p := Genus.width_bits (BitTape.Private.Class.padding N)
  simp only [BitTape.Private.Class.padding,List.length_replicate] at p
  simp only [NumericPrivateClassCm.header,BitTape.Private.Sentinel.header,NumericPrivateDrawCm.header,
    BitTape.Private.Class.padding,TreeIO.pair_width]
  omega

theorem header_rate (width : Rate 0 (fun N x => (raw N x).size)) :
    Rate 0 (fun N x => TreeIO.width (NumericPrivateClassCm.header (raw N x) N)) := by
  have c := Rate.c (X := X)
  exact (((c 4).left ((Rate.bits.add width).add BitTape.Private.Class.margin_rate)).add (c 5)).mono
    (Eventually.of_forall fun N x => header_width N (raw N x))

theorem price_rate (width : Rate 0 (fun N x => (raw N x).size)) :
    Rate 0 (fun N x => NumericPrivateClassCm.price (raw N x) N) := by
  let c := Rate.c (X := X)
  have h := horizon_rate width
  have m := BitTape.Private.Class.margin_rate (X := X)
  have bill := ((((visits_rate width).add ((c 20).left (h.add (c 1)))).add
    ((c 24).left (m.add (c 1)))).add (c 40)).add (c 50)
  have ceiling : Rate (X := X) 0 (fun N _ => BitTape.Private.Class.ceiling N) :=
    (c 20).left (Rate.bits.add (c 5))
  exact ((BitTape.Private.Observe.rate NumericPrivateClassCm.code (header_rate width) bill h ceiling).add h).add (c 3)

theorem call_rate (width : Rate 0 (fun N x => (raw N x).size)) :
    Rate 0 (fun N x => NumericPrivateClassCallCm.price (raw N x) N) := by
  have c := Rate.c (X := X)
  have start : Rate (X := X) 0 (fun N x => TreeIO.width (.pair (num (raw N x)) (num N))) :=
    (((c 4).left (width.add Rate.bits)).add (c 3)).mono (Eventually.of_forall fun N x => by
      rw [TreeIO.pair_width]
      have b := Genus.width_num (raw N x)
      have n := Genus.width_num N
      omega)
  have done : Rate (X := X) 0 (fun N x =>
      TreeIO.width (ScanReader.buffer (NumericPrivateClassCm.header (raw N x) N) [])) :=
    ((header_rate width).add (c 2)).mono (Eventually.of_forall fun N x => by
      simp only [ScanReader.buffer,List.reverse_nil,TreeIO.pair_width]
      change 1 + TreeIO.width (NumericPrivateClassCm.header (raw N x) N) + 1 ≤ _
      omega)
  have prepare := (c 10000).left ((Rate.bits.add (c 20)).pow 2)
  have visits := ((((c 40).left start).add ((c 40).left done)).add prepare).add (c 40)
  have bound := TreeIO.cubic_rate NumericPrivateClassCallCm.code visits
  simp only [zero_add] at bound
  have work : Rate (X := X) 0 (fun N x =>
      TreeIO.bill NumericPrivateClassCallCm.code (.pair (num (raw N x)) (num N))
        (ScanReader.buffer (NumericPrivateClassCm.header (raw N x) N) []) true
        (NumericPrivateClassCallCm.prepVisits (raw N x) N)) := by
    apply bound.mono
    exact Eventually.of_forall fun N x => TreeIO.cubic_bound _ _ _ _ _ _ (by rfl)
  exact ((work.add (c 1)).add (price_rate width))

end NumericPrivateClassRateCm

#print axioms NumericPrivateClassRateCm.visits_rate
#print axioms NumericPrivateClassRateCm.horizon_rate
#print axioms NumericPrivateClassRateCm.price_rate
#print axioms NumericPrivateClassRateCm.call_rate
