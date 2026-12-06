-- export: internal
-- licence: Apache-2.0
-- source: https://github.com/AxiomMath/LeanEval-solutions/tree/0d9be0a3aaad5d3c5479e7ea883224f9e040e07c/stacks/LeanEval/RamanujanPetersson/TauCeti/Compat/C2_Multiplicity.lean (commit 0d9be0a3aaad5d3c5479e7ea883224f9e040e07c); copied 2026-12-02 into lean-lib, module LeanEval.RamanujanPetersson.TauCeti.Compat.C2_Multiplicity -> TauCeti.Compat.C2_Multiplicity
/- Compatibility shim for Mathlib 16edf57de79 (port group c2). -/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Multiplicity

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

public section

theorem TauCeti.CompatC2.emultiplicity_span_eq_emultiplicity {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {a b : R} :
    emultiplicity (Ideal.span {a}) (Ideal.span {b}) = emultiplicity a b := by
  refine emultiplicity_eq_emultiplicity_iff.2 fun n => ?_
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
