/-
Vendored unchanged (except import paths and the grh-compact lakefile options, set
per file below) from grh-lean
(https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207),
file grh-compact/src/Lib/General/Algebra/SumOverUnits.lean.
Copyright 2026 Anthropic, PBC. Apache License, Version 2.0: see
RHFormalization/Vendor/GRH/LICENSE, NOTICE and ATTRIBUTION.md.
-/
import RHFormalization.Vendor.GRH.Lib.General.NumberTheory.ClassNumberBound

-- Options from grh-compact's lakefile.toml [leanOptions].
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! General lemmas of commutative and general algebra (textbook or folklore).

This file: Sum over Z/N, N prime, splits as zero term plus sum over units. -/

lemma sum_eq_add_sum_units {N} [Fact N.Prime] {V} [AddCommMonoid V] (f : ZMod N → V) : ∑ c, f c =
  f 0 +
  ∑ c : _ˣ, f c.1 := by simp [Fintype.sum_eq_add_sum_subtype_ne f 0, ← unitsEquivNeZero.sum_comp]
