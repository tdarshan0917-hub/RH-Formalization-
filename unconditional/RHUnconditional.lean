import Main
import RHFormalization.StageAUnconditional

/-! Unconditional corollaries: Mathlib's `RiemannHypothesis`, proved in `grh-lean`
(compact edition of Levent Alpöge's proof, with Claude), discharges the RH hypothesis of
von Koch's theorem (PNT+ fork, RHVonKoch) and of the HPdense equivalence (RH-Formalization-). -/

theorem vonKoch_unconditional : RHVonKoch.VonKochBound :=
  RHVonKoch.vonKoch_of_RH riemannHypothesis

theorem hPdense_unconditional : RHFormalization.HPdense :=
  RHFormalization.HPdense_iff_RH_mathlib.mpr riemannHypothesis

#print axioms vonKoch_unconditional
#print axioms hPdense_unconditional
