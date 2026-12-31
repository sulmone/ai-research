/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedFixedPrefixCm
public import WideReachedExportRateCm

@[expose] public section

/-! The fixed exporter has a rate bound from the measured number of
reached wide targets and the serialized width of one callback reply. -/
noncomputable section
namespace WideReachedFixedExportRateCm

open Filter BitTape BitTape.Packing
open BitYBackend (Rate Cost)
open WideReachedQueueArchiveCm (Item)
open WideReachedLiteralEmitterCm (emitter program)

set_option maxRecDepth 26000
set_option maxHeartbeats 3900000

def cap (B n : ℕ) :=
  let raw := n*(B+1)
  let cert := n*B
  3*raw+4+1+((3*raw+4)+1+(raw+1+1+WideReachedLiteralEmitterCm.fee .rule B n)+1+
    ((raw+1+1+WideReachedLiteralEmitterCm.fee .cert B n)+1+(cert+1)))

theorem bound {N : ℕ} (xs : List (Item N)) (B : ℕ) (fits : ∀x∈xs,x.room .cert≤B) :
    WideReachedFixedPrefixCm.exportFee xs B≤ cap B xs.length := by
  have raw := WideReachedExportRateCm.raw_length xs B fits
  have cert := WideReachedExportRateCm.cert_length xs B fits
  dsimp only [WideReachedFixedPrefixCm.exportFee,WideReachedLiteralExportCm.fee,cap]
  omega

theorem rate {X : ℕ→Type} {a : ℝ} {B n : Cost X} (widthRate : Rate 0 B) (countRate : Rate a n) :
    Rate a (fun N x=>cap (B N x) (n N x)) := by
  have constant (k : ℕ) := (Rate.c (X:=X) k).widen countRate.sign
  have raw := countRate.right (widthRate.add (Rate.c 1))
  have cert := countRate.right widthRate
  have copy := ((Rate.c 3).left raw).add (constant 4)
  have flip := (raw.add (constant 1)).add (constant 1)
  have rule := Walk.price_rate (program .rule) ((emitter .rule).fee_rate widthRate) countRate
  have gallery := Walk.price_rate (program .cert) ((emitter .cert).fee_rate widthRate) countRate
  have first := ((copy.add (constant 1)).add (flip.add rule)).add (constant 1)
  have second := ((flip.add gallery).add (constant 1)).add (cert.add (constant 1))
  exact (copy.add (constant 1)).add (first.add second)

end WideReachedFixedExportRateCm

#print axioms WideReachedFixedExportRateCm.bound
#print axioms WideReachedFixedExportRateCm.rate
