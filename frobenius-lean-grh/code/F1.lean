/-
Copyright (c) 2026 Diana Sulmone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diana Sulmone, Jarvis

Part of the F1 program (Child Branch B). This library depends on `lsernau/grh-lean` (Apache-2.0),
commit `72fead1`.
-/
import F1.TwistedEvaluation
import F1.LocalGram
import F1.SlopeForm
import F1.UntwistedFamily
import F1.UntwistedMainPair

/-!
# F1: the family-twisted evaluation inequality, and the family of trivial twists

* `F1.TwistedEvaluation`: the evaluation form of `New.TwistedLattice.covolume_add_index_nonneg`
  (no completion), and the case of one twist.
* `F1.LocalGram`: two bases at one finite place; the local step of the slope form.
* `F1.SlopeForm`: the infinite places, one prime, and the sum form of the inequality.
* `F1.UntwistedFamily`: the family of trivial twists is not a regular family of `grh-lean`.
* `F1.UntwistedMainPair`: for the trivial twist, the bound for the main pairs ("few congruences")
  fails at every step of the chain.
-/
