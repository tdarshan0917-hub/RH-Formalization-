# Trial energy: certified inputs that imply the Riemann Hypothesis

Branch `trial-energy`. Lean 4 v4.35.0, Mathlib 56a00585. Every endpoint below depends only on
`[propext, Classical.choice, Quot.sound]`. No Riemann Hypothesis or GRH theorem is imported.

## What is proved

The trial energy, with window k_σ(t) = (1 − e^{−σt})² and the normalisation Λ(n)/√n:

    P_σ(R) = Σ_{log n ≤ R} Λ(n) n^{−1/2} k_σ(R − log n) − ∫₀^R e^{x/2} k_σ(R − x) dx.

Each of the following inputs implies Mathlib's `RiemannHypothesis`:

| Input | Theorem | File |
|---|---|---|
| ψ(t) ≤ t + C√t (log t)^k for t ≥ 1 | `riemannHypothesis_of_psi_bound` | `Engine.lean` |
| P_σ(R) ≤ e^{εR} eventually, every ε > 0 (σ ≥ 1/2) | `riemannHypothesis_of_trialEnergy_subexp` | `EngineDirect.lean` |
| P_σ(R) ≤ A(1 + R)^k | `riemannHypothesis_of_trialEnergy_poly` | `EngineDirect.lean` |
| P_σ(R) ≥ −e^{εR} eventually, every ε > 0 | `riemannHypothesis_of_trialEnergy_lower` | `EngineLower.lean` |
| P_{σ,1−χ_d}(R) ≤ e^{εR}, every prime d ≡ 7 mod 8 | `riemannHypothesis_of_twisted_subexp` | `TwistedEngine.lean` |
| P_{σ,1−χ_d}(R) ≥ −e^{εR}, every prime d ≡ 7 mod 8 | `riemannHypothesis_of_twisted_lower` | `TwistedLower.lean` |

Here χ_d is the Legendre symbol (·/d) (grh-lean's `quadTwist 1 d`) and P_{σ,c} replaces Λ(n)
by c(n)Λ(n), so 1 − χ_d weights the primes that do not split in Q(√−d).

## Proof outline (file order)

1. `ZetaNegReal` — ζ(x) < 0 on (0, 1).
2. `TrialKernel`, `Compensator`, `ShiftedKernel`, `Spikes`, `SpikeLaplace`, `PrimeLaplace`,
   `PrimeIntegrable`, `TrialLaplace` — Laplace transform of P_σ is
   M_σ(u)(−ζ′/ζ(u + 1/2) − 1/(u − 1/2)), M_σ(u) = 2σ²/(u(u+σ)(u+2σ)).
3. `Weight`, `PsiBound` — P_σ is a positive average of ψ(e^x) − e^x; a one-sided ψ bound gives
   polynomial growth.
4. `LandauGrowth`, `LandauTransform`, `LandauAnalytic`, `LandauResidue` — P_σ satisfies the
   hypotheses of Landau's lemma (`isPolar_landauE`).
5. `Engine`, `EngineDirect`, `EngineLower` — the untwisted endpoints.
6. `WeightedSpikes`, `TwistedLandau`, `TwistedEngine`, `TwistedLower` — the non-split filtered
   energy and its endpoints, using grh-lean's zero-density lemma to pick the twist.

## Vendored code

`RHFormalization/Vendor/GRH/` contains 16 files from grh-lean
(https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207),
Apache License 2.0, Copyright 2026 Anthropic, PBC: Landau's lemma (`IsPolar.landau`), the
L-function lemmas it uses, and the twist-selection lemma `exists_entireL_quadTwist_ne_zero`. Only
import paths were changed. See that folder's README, LICENSE, NOTICE and ATTRIBUTION.md.

## Audit

    lake build RHFormalization.TrialEnergy.Audit

prints the axioms of all six endpoint theorems.

## What remains open

None of the inputs is proved here. Each is equivalent in strength to RH; the chain reduces RH to
any one of them, machine-checked.

Independent researcher: Travis Darshan. AI-assisted: the formalization was prepared with Claude
(Anthropic).
