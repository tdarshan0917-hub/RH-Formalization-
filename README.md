# RH-Formalization — paper release

**Travis Darshan**, Independent researcher · ORCID [0009-0002-9940-0815](https://orcid.org/0009-0002-9940-0815)

*Prepared with AI assistance (Claude, Anthropic; ChatGPT, OpenAI; Gemini, Google). The author directed the work and is responsible for its content.*

This branch is the Lean 4 artifact for the paper **"A prime-weighted operator criterion for the Riemann Hypothesis, machine-checked in Lean 4."** It contains only the files the paper's results depend on: 699 Lean files (83,143 lines) plus one root file, `RHFormalization/PaperResults.lean`. The full development history, including earlier routes and probe files, stays on the other branches of this repository.

## Main result

```lean
def HPdense : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ Ω →
    ∃ Cp : ℝ, ∀ n, ∀ s ∈ K,
      ‖(2:ℂ) * denseFreePairedTransform n s - compensatorM n s‖ ≤ Cp

theorem HPdense_iff_RH_mathlib : HPdense ↔ _root_.RiemannHypothesis
```

Here `Ω = ℂ ∖ (−∞, 0]`, `denseFreePairedTransform n s` is the prime-weighted trace of a finite Galerkin operator family on the dense schedule, and `compensatorM n s` is its explicit compensator. `_root_.RiemannHypothesis` is Mathlib's statement. The equivalence has no hypotheses.

## What `verify.sh` checks

`verify.sh` builds everything and prints the axioms of each of the 63 theorems below. It passes only if every one depends on nothing beyond Lean's three standard axioms, `[propext, Classical.choice, Quot.sound]`.

### Criterion and pole geometry

| Theorem | File |
|---|---|
| `RHFormalization.criticalLine_polePoint_on_cut` | `RHFormalization/PoleGeometry.lean` |
| `RHFormalization.offCritical_of_polePoint_mem_Omega` | `RHFormalization/MeromorphyAssembly.lean` |
| `RHFormalization.polePoint_re_formula` | `RHFormalization/PoleGeometry.lean` |
| `RHFormalization.polePoint_im_formula` | `RHFormalization/PoleGeometry.lean` |
| `RHFormalization.RH_semantic_lock` | `RHFormalization/RHSemanticLock.lean` |
| `RHFormalization.TmatrixElement_diag_eval` | `RHFormalization/GalerkinDiagonalFormula.lean` |
| `RHFormalization.starObject_square_stage_closed` | `RHFormalization/PolylogStageClosedForm.lean` |

### Stage A: HPdense implies RH

| Theorem | File |
|---|---|
| `RHFormalization.RH_from_pairedTransform_only_dense` | `RHFormalization/DenseSealEndpoint.lean` |
| `RHFormalization.RH_from_pairedTransform_only_dense_mathlib` | `RHFormalization/RHSemanticLock.lean` |
| `RHFormalization.RH_of_HPdense` | `RHFormalization/StageAEquivalence.lean` |
| `RHFormalization.denseFreePairedTransform_route_lock` | `RHFormalization/DenseSealEndpoint.lean` |
| `RHFormalization.BcorrWinDense_uniform_bound` | `RHFormalization/DenseWindowBound.lean` |
| `RHFormalization.denseGalerkinTransformDefect_loc_bdd` | `RHFormalization/DenseDefectLocBdd.lean` |
| `RHFormalization.RH_from_compensatedB_locbdd` | `RHFormalization/CompensatedBDecisiveEndpoint.lean` |
| `RHFormalization.compensatedBFamily_holo` | `RHFormalization/CompensatedBDecisiveEndpoint.lean` |
| `RHFormalization.ascoliExtraction_of_loc_bdd` | `RHFormalization/AscoliLocBddBridge.lean` |
| `RHFormalization.RH_from_holomorphic_remainder` | `RHFormalization/DecodedFlatTerminus.lean` |
| `RHFormalization.RH_from_D_with_prime_interface` | `RHFormalization/HonestEndpointV7.lean` |
| `RHFormalization.compensatorM_overlap0` | `RHFormalization/DBFFCompensator.lean` |
| `RHFormalization.sqrt_ne_half` | `RHFormalization/DBFFCompensator.lean` |
| `RHFormalization.sqrtRe_min` | `RHFormalization/PolylogEndpoint.lean` |
| `RHFormalization.halfDenom_min` | `RHFormalization/PolylogSquareStageBridge.lean` |
| `RHFormalization.windowFactor_split` | `RHFormalization/GalerkinOneLetterNormalizationLock.lean` |

### Converse and the equivalence

| Theorem | File |
|---|---|
| `RHFormalization.HPdense_iff_RH_unconditional` | `RHFormalization/StageAUnconditional.lean` |
| `RHFormalization.HPdense_iff_RH_mathlib` | `RHFormalization/StageAUnconditional.lean` |
| `RHFormalization.HPdense_iff_RH` | `RHFormalization/StageAEquivalence.lean` |
| `RHFormalization.hPdense_of_vonKoch` | `RHFormalization/VonKochToStageA.lean` |
| `RHFormalization.RH_of_vonKoch` | `RHFormalization/VonKochToStageA.lean` |
| `RHVonKoch.vonKoch_of_RH` | PNT+ fork `rh-von-koch`: `RHVonKoch/VonKoch.lean` |
| `RHFormalization.starObject_eq_vmReal` | `RHFormalization/VonKochToStageA.lean` |
| `RHFormalization.starObject_locbdd_of_vonKoch` | `RHFormalization/VonKochToStageA.lean` |
| `RHFormalization.vmDiscrepancyReal_bound` | `RHFormalization/VonKochDiscrepancyBound.lean` |
| `RHFormalization.compensatedB_locbdd_of_starObject_locbdd` | `RHFormalization/RHConverseStageA.lean` |
| `RHFormalization.hPdense_of_compensatedB_locbdd` | `RHFormalization/RHConverseStageA.lean` |
| `RHFormalization.hPdense_of_starObject_locbdd` | `RHFormalization/RHConverseStageA.lean` |

### Energy route and obstructions

| Theorem | File |
|---|---|
| `RHFormalization.RH_of_denseQV_uniform` | `RHFormalization/DenseSealB8.lean` |
| `RHFormalization.hP_dense_of_denseQV_uniform` | `RHFormalization/DenseSealB8.lean` |
| `RHFormalization.denseBridge_identity` | `RHFormalization/DenseBridgeIdentity.lean` |
| `RHFormalization.denseRemainder_bounded_on_compact` | `RHFormalization/DenseBridgeIdentity.lean` |
| `RHFormalization.denseCenteredTrace_sq_le` | `RHFormalization/DenseTraceCS.lean` |
| `RHFormalization.trace_diag_cauchy_schwarz` | `RHFormalization/DenseWeightedCS.lean` |
| `RHFormalization.denseAV_posDef` | `RHFormalization/DensePerturbedEnergy.lean` |
| `RHFormalization.denseQV_nonneg` | `RHFormalization/DensePerturbedEnergy.lean` |
| `RHFormalization.denseV_diag_le_rate` | `RHFormalization/DensePerturbedEnergy.lean` |
| `RHFormalization.denseV_form_nonneg` | `RHFormalization/DenseDecodedPotential.lean` |
| `RHFormalization.denseQV_ge_diag_sum` | `RHFormalization/DenseEnergyLowerBound.lean` |
| `RHFormalization.denseCenteredMatrix_diag_closed` | `RHFormalization/DenseCenteredDiagClosed.lean` |
| `RHFormalization.abs_diag_sub_lowFreqWitness_le` | `RHFormalization/DenseDiagLowFreqSplit.lean` |
| `RHFormalization.cos_sq_add_cos_sq_quarter_ge` | `RHFormalization/DenseTwoModeCos.lean` |
| `RHFormalization.pair_sq_ge_of_phase` | `RHFormalization/DensePairBlocks.lean` |
| `RHFormalization.sum_range_two_blocks` | `RHFormalization/DensePairBlocks.lean` |
| `RHFormalization.rawGaussianFrame_bessel_ge` | `RHFormalization/RawGaussianFrameObstruction.lean` |
| `RHFormalization.rawGaussianFrame_bessel_ge_of_shell_count` | `RHFormalization/RawGaussianFrameObstruction.lean` |

### One-sided bounds: trial energies and the hinge transfer

| Theorem | File |
|---|---|
| `RHFormalization.TrialEnergy.riemannHypothesis_of_psi_bound` | `RHFormalization/TrialEnergy/Engine.lean` |
| `RHFormalization.TrialEnergy.riemannHypothesis_of_trialEnergy_subexp` | `RHFormalization/TrialEnergy/EngineDirect.lean` |
| `RHFormalization.TrialEnergy.riemannHypothesis_of_trialEnergy_poly` | `RHFormalization/TrialEnergy/EngineDirect.lean` |
| `RHFormalization.TrialEnergy.riemannHypothesis_of_trialEnergy_lower` | `RHFormalization/TrialEnergy/EngineLower.lean` |
| `RHFormalization.TrialEnergy.riemannHypothesis_of_twisted_subexp` | `RHFormalization/TrialEnergy/TwistedEngine.lean` |
| `RHFormalization.TrialEnergy.riemannHypothesis_of_twisted_lower` | `RHFormalization/TrialEnergy/TwistedLower.lean` |
| `RHFormalization.TrialEnergy.integral_hinge` | `RHFormalization/TrialEnergy/HingeTransfer.lean` |
| `RHFormalization.TrialEnergy.integral_hinge_mean` | `RHFormalization/TrialEnergy/HingeTransfer.lean` |
| `RHFormalization.TrialEnergy.compensator_half` | `RHFormalization/TrialEnergy/HingeTransfer.lean` |
| `RHFormalization.TrialEnergy.twistedEnergy_half_eq_hinge` | `RHFormalization/TrialEnergy/HingeTransfer.lean` |

## How to verify

Requirements: [elan](https://github.com/leanprover/elan) and git. The Lean version (v4.35.0) is pinned in `lean-toolchain`; Mathlib and the PrimeNumberTheoremAnd fork are pinned in `lake-manifest.json`.

```
git clone https://github.com/tdarshan0917-hub/RH-Formalization-.git
cd RH-Formalization-
git checkout release
bash verify.sh
```

The last line should read `PASS: 63 theorems, only [propext, Classical.choice, Quot.sound]`.

## Dependencies

- **Mathlib**, at the commit pinned by PrimeNumberTheoremAnd.
- **PrimeNumberTheoremAnd**, fork [`tdarshan0917-hub/PrimeNumberTheoremAnd`](https://github.com/tdarshan0917-hub/PrimeNumberTheoremAnd/tree/rh-von-koch), commit `3bec220`. Its `RHVonKoch/` folder holds the formalization of von Koch's theorem (`RHVonKoch.vonKoch_of_RH`).
- **`RHFormalization/Vendor/GRH/`**: 16 files copied from grh-lean under the Apache License 2.0; see `LICENSE`, `NOTICE` and `README.md` in that folder. They supply Landau's lemma and a twist-selection lemma used by the twisted trial-energy theorems.

## Rights and citation

Copyright © 2026 Travis Darshan, licensed under the Apache License 2.0 (see `LICENSE` and `COPYRIGHT.md`). The files in `RHFormalization/Vendor/GRH/` are © Anthropic, PBC, also under the Apache License 2.0. To cite this work, see `CITATION.cff`.
