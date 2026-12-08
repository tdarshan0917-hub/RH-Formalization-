# Unconditional corollaries

Two theorems, each depending only on [propext, Classical.choice, Quot.sound]:

- `vonKoch_unconditional`: psi(x) = x + O(x^(1/2+eps)) for every eps > 0, with no hypothesis.
- `hPdense_unconditional`: HPdense, the zeta-free criterion of this repository, holds.

They combine this repository's `HPdense_iff_RH_mathlib` and the von Koch theorem
(PNT+ fork, branch rh-von-koch) with Mathlib's `RiemannHypothesis` as proved in
grh-lean (https://github.com/lsernau/grh-lean, compact edition, commit 72fead1),
a rewriting of Levent Alpöge's Lean proof, with Claude.

Separate Lake project (Lean v4.35.0, Mathlib 56a00585). Build here with:
lake exe cache get && lake build   (1-3 hours; 24 GB RAM recommended; keep the charger connected)

Verified 2026-12-08. Prepared with AI assistance (Claude, Anthropic).
