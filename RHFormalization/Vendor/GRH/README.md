# Vendored: Landau's lemma from grh-lean

These seven files are copied from grh-lean (https://github.com/lsernau/grh-lean,
commit 72fead102f663d5c7a407964a13dc0cf9d977207, folder grh-compact/src), Apache License 2.0,
Copyright 2026 Anthropic, PBC. They are the import closure of
`Lib/Analytic/Landau/PolarLandau.lean`, which proves Landau's lemma on Laplace transforms of
one sign (`IsPolar.landau`; Montgomery–Vaughan, Multiplicative Number Theory I, Lemma 15.1).

Only the `import` lines were changed (`Lib.` → `RHFormalization.Vendor.GRH.Lib.`); each file also
gets a header comment and `set_option` lines reproducing grh-compact's lakefile `[leanOptions]`. No Riemann Hypothesis or GRH theorem is in these files or
imported by them. LICENSE, NOTICE and the relevant rows of ATTRIBUTION.md are copied alongside.

## Second batch: twist selection

Nine more files from the same commit, the import closure of
`Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean` beyond the first batch. It proves
`exists_entireL_quadTwist_ne_zero`: given β > 1/2 and a height y, some prime d in a residue class
has L(s, χ·(·/d)) ≠ 0 for Re s ≥ β, |Im s| ≤ y (zero density for quadratic twists). Same changes as
above (import paths, header, lakefile options). No Riemann Hypothesis or GRH theorem is included.
