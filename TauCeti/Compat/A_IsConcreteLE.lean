-- export: internal
-- licence: Apache-2.0
-- source: https://github.com/AxiomMath/LeanEval-solutions/tree/0d9be0a3aaad5d3c5479e7ea883224f9e040e07c/stacks/LeanEval/RamanujanPetersson/TauCeti/Compat/A_IsConcreteLE.lean (commit 0d9be0a3aaad5d3c5479e7ea883224f9e040e07c); copied 2026-12-02 into lean-lib, module LeanEval.RamanujanPetersson.TauCeti.Compat.A_IsConcreteLE -> TauCeti.Compat.A_IsConcreteLE
/- Compatibility shim for Mathlib 16edf57de79, which predates `IsConcreteLE`
   (newer Mathlib: `Mathlib/Basic/SetLike/Basic.lean`, Apache-2.0, Mathlib contributors).
   Here the lemmas are stated for `SetLike` types (whose order is set inclusion). -/
module

public import Mathlib.Data.SetLike.Basic
public import Mathlib.Basic.SetLike.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

public section

-- The `IsConcreteLE` API is now in Mathlib (`Mathlib.Basic.SetLike.Basic`).
