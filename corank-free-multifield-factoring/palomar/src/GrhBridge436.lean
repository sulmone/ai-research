/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Main
public import PaperTheorem
import all Main
import all PaperTheorem

@[expose] public section

namespace GrhBridge436

theorem primitiveDirichletGRH : PaperTheorem.PrimitiveDirichletGRH := by
  intro m _ χ s hPrimitive _ hPositive hLessThanOne hZero
  exact Main.LFunction_eq_zero_re_of_isPrimitive m χ hPrimitive s hPositive hLessThanOne hZero

end GrhBridge436
