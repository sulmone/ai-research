-- export: internal
-- licence: Apache-2.0
-- source: https://github.com/AxiomMath/LeanEval-solutions/tree/0d9be0a3aaad5d3c5479e7ea883224f9e040e07c/stacks/LeanEval/RamanujanPetersson/TauCeti/Compat/F_QuadraticAlgebra.lean (commit 0d9be0a3aaad5d3c5479e7ea883224f9e040e07c); copied 2026-12-02 into lean-lib, module LeanEval.RamanujanPetersson.TauCeti.Compat.F_QuadraticAlgebra -> TauCeti.Compat.F_QuadraticAlgebra
/- Vendored from TauCetiProject/TauCeti
   (https://github.com/TauCetiProject/TauCeti), commit 12f052f135ad64b77f5eb238c44a85138a7b175d, Apache-2.0 license
   (see TauCeti/LICENSE). Authors: The Tau Ceti contributors. Modifications: adapted to
   Mathlib 16edf57de79 / Lean v4.34.0-rc2. -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.RingTheory.Norm.Defs

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

/-! Compat (group f): the field norm of a quadratic algebra is its `QuadraticAlgebra.norm`. -/

@[expose] public section

theorem Algebra.norm_quadraticAlgebra_apply {R : Type*} [CommRing R] {a b : R}
    (z : QuadraticAlgebra R a b) : Algebra.norm R z = z.norm := by
  rw [Algebra.norm_apply, ← QuadraticAlgebra.det_toLinearMap_eq_norm]
  rfl
