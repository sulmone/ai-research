/- SPDX-License-Identifier: Apache-2.0 -/
import Main
import PaperTheorem

namespace GrhBridge436

theorem primitiveDirichletGRH : PaperTheorem.PrimitiveDirichletGRH := by
  intro m _ χ s hPrimitive _ hPositive hLessThanOne hZero
  exact Main.LFunction_eq_zero_re_of_isPrimitive m χ hPrimitive s hPositive hLessThanOne hZero

end GrhBridge436
