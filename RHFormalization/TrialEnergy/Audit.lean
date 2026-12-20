import RHFormalization.TrialEnergy.EngineLower
import RHFormalization.TrialEnergy.TwistedLower

/-!
# Trial-energy chain: one-file audit

Imports the whole chain and prints the axioms of every endpoint theorem. Each should report only
`[propext, Classical.choice, Quot.sound]`.

Four certified inputs, each implying Mathlib's `RiemannHypothesis`:
1. upper bound on P_σ (or a one-sided ψ bound);
2. lower bound on P_σ;
3. upper bound on the non-split energy P_{σ,1−χ_d} for every prime d ≡ 7 mod 8;
4. lower bound on the same.
-/

open RHFormalization.TrialEnergy

#check @riemannHypothesis_of_psi_bound
#check @riemannHypothesis_of_trialEnergy_subexp
#check @riemannHypothesis_of_trialEnergy_poly
#check @riemannHypothesis_of_trialEnergy_lower
#check @riemannHypothesis_of_twisted_subexp
#check @riemannHypothesis_of_twisted_lower

#print axioms riemannHypothesis_of_psi_bound
#print axioms riemannHypothesis_of_trialEnergy_subexp
#print axioms riemannHypothesis_of_trialEnergy_poly
#print axioms riemannHypothesis_of_trialEnergy_lower
#print axioms riemannHypothesis_of_twisted_subexp
#print axioms riemannHypothesis_of_twisted_lower
