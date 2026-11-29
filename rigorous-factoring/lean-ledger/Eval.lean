import Ledger

open Ledger

-- The universal private-screen theorem permits one representative in the output.
-- The Python ledger groups products with root verification. It has no separate
-- printing key for the single sorting pass, which the audit prices at b.
def displayRows : List (String × ℚ) := [
  ("private screens", privateScreen m),
  ("shape draws", shapeDraws),
  ("raw near", rawNear), ("raw far", rawFar), ("raw top", rawTop),
  ("recognition near", recognitionNear), ("recognition far", recognitionFar),
  ("recognition top", recognitionTop), ("trial division and setup", trialDivisionSetup),
  ("assembly", assembly), ("dependence", dependence),
  ("products", products), ("root verification", rootVerification),
  ("short probes", shortProbes), ("retained signs", retainedSigns),
  ("sorting", sorting), ("expanded signs", expandedSigns), ("admissions", admissions)
]

def printValues (tag : String) (items : List (String × ℚ)) : IO Unit :=
  items.forM fun (name, q) => IO.println s!"{tag}\t{name}\t{q.num}/{q.den}"

#eval printValues "row" displayRows
#eval printValues "margin" margins
#eval printValues "gap" [("shape draws", budget-shapeDraws), ("raw near", budget-rawNear)]
