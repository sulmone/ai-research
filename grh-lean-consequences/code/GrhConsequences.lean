-- Shared analytic interface (definitions; the analytic hypotheses are not proved here)
import GrhConsequences.CharSum
-- Deterministic primitive roots (Bach 1997 construction)
import GrhConsequences.PrimRoot.Group
import GrhConsequences.PrimRoot.Factor
import GrhConsequences.PrimRoot.Algorithm
import GrhConsequences.PrimRoot.Analytic
import GrhConsequences.PrimRoot.Skeleton
import GrhConsequences.PrimRoot.FromSubgroup
-- Small Miller witnesses (Miller 1976, Bach 1990)
import GrhConsequences.Miller.Group
import GrhConsequences.Miller.Bach
import GrhConsequences.Miller.Analytic
import GrhConsequences.Miller.Checks
-- Self-contained steps of IACR ePrint 2026/3020 and its improvement round
import GrhConsequences.Eprint3020.CosetUpdate
import GrhConsequences.Eprint3020.CosetUpdateExample
import GrhConsequences.Eprint3020.FixedShift
import GrhConsequences.Eprint3020.Bezout
import GrhConsequences.Eprint3020.ParityDescent
import GrhConsequences.Eprint3020.SecondMoment
import GrhConsequences.Eprint3020.Coverage
import GrhConsequences.Eprint3020.CoverageExample
import GrhConsequences.Eprint3020.Recombination.Basic
import GrhConsequences.Eprint3020.Recombination.BTN
import GrhConsequences.Eprint3020.Recombination.Packet
