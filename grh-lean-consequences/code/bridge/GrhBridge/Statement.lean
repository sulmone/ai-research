import Main
import GrhConsequences.CharSum

/-!
# The GRH statement: our copy agrees with grh-lean's, and grh-lean proves it

`CharSum.DirichletLNonvanishingRightOfHalf` (core library) is a verbatim copy of grh-lean's
`DirichletLNonvanishingRightOfHalf` (`src/Statements.lean`, commit 72fead1). The two are equal
by definition (`Iff.rfl` below), so grh-lean's theorem `LFunction_ne_zero_of_half_lt_re`
discharges every GRH hypothesis of the core library.
-/

namespace GrhBridge

theorem grh_statement_agrees :
    CharSum.DirichletLNonvanishingRightOfHalf ↔ _root_.DirichletLNonvanishingRightOfHalf :=
  Iff.rfl

/-- grh-lean's theorem, at the type of the core library's copy of its statement. -/
theorem grh : CharSum.DirichletLNonvanishingRightOfHalf := LFunction_ne_zero_of_half_lt_re

end GrhBridge
