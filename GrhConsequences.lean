module

-- Shared analytic interface (definitions; the analytic hypotheses are not proved here)
public import GrhConsequences.CharSum
-- Deterministic primitive roots (Bach 1997 construction)
public import GrhConsequences.PrimRoot.Group
public import GrhConsequences.PrimRoot.Factor
public import GrhConsequences.PrimRoot.Algorithm
public import GrhConsequences.PrimRoot.Analytic
public import GrhConsequences.PrimRoot.Skeleton
public import GrhConsequences.PrimRoot.FromSubgroup
-- Small Miller witnesses (Miller 1976, Bach 1990)
public import GrhConsequences.Miller.Group
public import GrhConsequences.Miller.Bach
public import GrhConsequences.Miller.Analytic
public import GrhConsequences.Miller.Checks
-- Self-contained steps of IACR ePrint 2026/3020 and its improvement round
public import GrhConsequences.Eprint3020.CosetUpdate
public import GrhConsequences.Eprint3020.CosetUpdateExample
public import GrhConsequences.Eprint3020.FixedShift
public import GrhConsequences.Eprint3020.Bezout
public import GrhConsequences.Eprint3020.ParityDescent
public import GrhConsequences.Eprint3020.SecondMoment
public import GrhConsequences.Eprint3020.Coverage
public import GrhConsequences.Eprint3020.CoverageExample
public import GrhConsequences.Eprint3020.Recombination.Basic
public import GrhConsequences.Eprint3020.Recombination.BTN
public import GrhConsequences.Eprint3020.Recombination.Packet
