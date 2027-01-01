#!/usr/bin/env bash
# Builds the release and checks that every theorem cited in the paper
# depends only on Lean's three standard axioms.
set -euo pipefail
lake exe cache get
lake build
cat > AxiomCheck.lean << 'LEAN'
import RHFormalization.PaperResults
#print axioms RHFormalization.RH_from_pairedTransform_only_dense
#print axioms RHFormalization.RH_semantic_lock
#print axioms RHFormalization.RH_from_pairedTransform_only_dense_mathlib
#print axioms RHFormalization.hPdense_of_vonKoch
#print axioms RHFormalization.HPdense_iff_RH
#print axioms RHFormalization.HPdense_iff_RH_unconditional
#print axioms RHFormalization.HPdense_iff_RH_mathlib
#print axioms RHFormalization.BcorrWinDense_uniform_bound
#print axioms RHFormalization.RH_from_D_with_prime_interface
#print axioms RHFormalization.RH_from_compensatedB_locbdd
#print axioms RHFormalization.RH_from_holomorphic_remainder
#print axioms RHFormalization.RH_of_HPdense
#print axioms RHFormalization.RH_of_denseQV_uniform
#print axioms RHFormalization.RH_of_vonKoch
#print axioms RHFormalization.TmatrixElement_diag_eval
#print axioms RHFormalization.abs_diag_sub_lowFreqWitness_le
#print axioms RHFormalization.ascoliExtraction_of_loc_bdd
#print axioms RHFormalization.compensatedBFamily_holo
#print axioms RHFormalization.compensatedB_locbdd_of_starObject_locbdd
#print axioms RHFormalization.compensatorM_overlap0
#print axioms RHFormalization.cos_sq_add_cos_sq_quarter_ge
#print axioms RHFormalization.criticalLine_polePoint_on_cut
#print axioms RHFormalization.denseAV_posDef
#print axioms RHFormalization.denseBridge_identity
#print axioms RHFormalization.denseCenteredMatrix_diag_closed
#print axioms RHFormalization.denseCenteredTrace_sq_le
#print axioms RHFormalization.denseFreePairedTransform_route_lock
#print axioms RHFormalization.denseGalerkinTransformDefect_loc_bdd
#print axioms RHFormalization.denseQV_ge_diag_sum
#print axioms RHFormalization.denseQV_nonneg
#print axioms RHFormalization.denseRemainder_bounded_on_compact
#print axioms RHFormalization.denseV_diag_le_rate
#print axioms RHFormalization.denseV_form_nonneg
#print axioms RHFormalization.hP_dense_of_denseQV_uniform
#print axioms RHFormalization.hPdense_of_compensatedB_locbdd
#print axioms RHFormalization.hPdense_of_starObject_locbdd
#print axioms RHFormalization.halfDenom_min
#print axioms RHFormalization.offCritical_of_polePoint_mem_Omega
#print axioms RHFormalization.pair_sq_ge_of_phase
#print axioms RHFormalization.polePoint_im_formula
#print axioms RHFormalization.polePoint_re_formula
#print axioms RHFormalization.rawGaussianFrame_bessel_ge
#print axioms RHFormalization.rawGaussianFrame_bessel_ge_of_shell_count
#print axioms RHFormalization.sqrtRe_min
#print axioms RHFormalization.sqrt_ne_half
#print axioms RHFormalization.starObject_eq_vmReal
#print axioms RHFormalization.starObject_locbdd_of_vonKoch
#print axioms RHFormalization.starObject_square_stage_closed
#print axioms RHFormalization.sum_range_two_blocks
#print axioms RHFormalization.trace_diag_cauchy_schwarz
#print axioms RHFormalization.vmDiscrepancyReal_bound
#print axioms RHFormalization.windowFactor_split
#print axioms RHVonKoch.vonKoch_of_RH
#print axioms RHFormalization.TrialEnergy.riemannHypothesis_of_psi_bound
#print axioms RHFormalization.TrialEnergy.riemannHypothesis_of_trialEnergy_lower
#print axioms RHFormalization.TrialEnergy.riemannHypothesis_of_trialEnergy_poly
#print axioms RHFormalization.TrialEnergy.riemannHypothesis_of_trialEnergy_subexp
#print axioms RHFormalization.TrialEnergy.riemannHypothesis_of_twisted_lower
#print axioms RHFormalization.TrialEnergy.riemannHypothesis_of_twisted_subexp
#print axioms RHFormalization.TrialEnergy.integral_hinge
#print axioms RHFormalization.TrialEnergy.integral_hinge_mean
#print axioms RHFormalization.TrialEnergy.compensator_half
#print axioms RHFormalization.TrialEnergy.twistedEnergy_half_eq_hinge
LEAN
EXPECTED=63
out=$(lake env lean AxiomCheck.lean 2>&1) || { echo "$out"; echo "FAIL: AxiomCheck did not compile"; exit 1; }
echo "$out"
n=$(echo "$out" | grep -cE "depends on axioms|does not depend on any axioms" || true)
bad=$(echo "$out" | tr '\n' ' ' | grep -oE "depends on axioms: \[[^]]*\]" | sed -E 's/.*\[(.*)\]/\1/' | tr ',' '\n' \
      | sed 's/ //g' | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
if [ "$n" -ne "$EXPECTED" ]; then echo "FAIL: expected $EXPECTED axiom reports, got $n"; exit 1; fi
if [ -n "$bad" ]; then echo "FAIL: unexpected axioms: $bad"; exit 1; fi
echo "PASS: $EXPECTED theorems, only [propext, Classical.choice, Quot.sound]"
