-- Adapted for DLP M6. See LICENSE for the Apache-2.0 terms.
-- Prove2me | Definitions.Def_DetDLP_BTN
-- name    : DetDLP_BTN
-- status  : Definition
-- author  : @Bingsheng
-- created : 2026-11-23T09:04:45.11224+00:00
-- url     : https://prove2.me/theorems/8db87421-081b-4465-85e1-18766f5b6ebe
module

public import ParsimoniousMultiplier

@[expose] public section

namespace DetDLP

abbrev BipartiteMultigraph := DLP.BipartiteMultigraph
abbrev IsParsimonious := @DLP.IsParsimonious
abbrev polyBound := DLP.polyBound

/-- Unsigned little-endian value of a `d`-bit vector `v : Fin d → Bool`: `∑_{i<d} v_i 2^i`. -/
def bitsToNat {d : ℕ} (v : Fin d → Bool) : ℕ :=
  ∑ i : Fin d, (if v i then 1 else 0) * 2 ^ i.val

end DetDLP
