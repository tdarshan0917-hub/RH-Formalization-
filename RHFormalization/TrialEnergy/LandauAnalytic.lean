import RHFormalization.TrialEnergy.LandauTransform

/-!
# Trial energy, piece 4b-3: Φ is meromorphic, and (s − 1)Φ(s) is analytic on Re s ≥ 1

Φ(s) = M_σ(s − 1/2) · (−Z′/Z(s)) with Z(s) = (s − 1)ζ(s) entire.

* Meromorphic everywhere: Z is entire, so Z′/Z is meromorphic; M_σ(s − 1/2) is rational.
* Analytic at every s with Re s ≥ 1: Z(s) ≠ 0 there (grh-lean `entireL_ne_zero`, i.e. ζ has no
  zeros on Re s ≥ 1 and Z(1) = 1 ≠ 0), and the denominator of M_σ(s − 1/2) has factors with real
  parts ≥ 1/2 > 0. Hence (s − 1)Φ(s) is analytic on Re s ≥ 1 too.
-/

open Complex

namespace RHFormalization.TrialEnergy

lemma meromorphic_landauPhi (σ : ℝ) : Meromorphic (landauPhi σ) := by
  intro x
  have hZ : MeromorphicAt zetaEntire x := (analyticAt_entireL 1 x).meromorphicAt
  have hL : MeromorphicAt (logDeriv zetaEntire) x := hZ.logDeriv
  have hW : MeromorphicAt (fun z : ℂ ↦ windowM σ (z - 1 / 2)) x := by
    unfold windowM
    fun_prop
  exact hW.mul hL.neg

lemma windowM_den_ne_zero {σ : ℝ} (hσ : 0 < σ) {s : ℂ} (hs : 1 ≤ s.re) :
    (s - 1 / 2) * (s - 1 / 2 + σ) * (s - 1 / 2 + 2 * σ) ≠ 0 := by
  have h1 : s - 1 / 2 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have h2 : s - 1 / 2 + σ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have h3 : s - 1 / 2 + 2 * σ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

lemma analyticAt_landauPhi {σ : ℝ} (hσ : 0 < σ) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (landauPhi σ) s := by
  have hZ0 : zetaEntire s ≠ 0 := entireL_ne_zero 1 hs
  have hA : AnalyticAt ℂ zetaEntire s := analyticAt_entireL 1 s
  have hL : AnalyticAt ℂ (logDeriv zetaEntire) s := by
    have e : logDeriv zetaEntire = fun z ↦ deriv zetaEntire z / zetaEntire z := rfl
    rw [e]
    exact hA.deriv.div hA hZ0
  have hW : AnalyticAt ℂ (fun z : ℂ ↦ windowM σ (z - 1 / 2)) s := by
    unfold windowM
    exact analyticAt_const.div (by fun_prop) (windowM_den_ne_zero hσ hs)
  exact hW.mul hL.neg

/-- **Landau's analyticity hypothesis:** (s − 1)Φ(s) is analytic on Re s ≥ 1. -/
lemma analyticOnNhd_sub_one_mul_landauPhi {σ : ℝ} (hσ : 0 < σ) :
    AnalyticOnNhd ℂ (fun s ↦ (s - 1) * landauPhi σ s) {s | 1 ≤ s.re} := by
  intro s hs
  have h := analyticAt_landauPhi hσ (s := s) hs
  fun_prop

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.meromorphic_landauPhi
#print axioms RHFormalization.TrialEnergy.analyticAt_landauPhi
#print axioms RHFormalization.TrialEnergy.analyticOnNhd_sub_one_mul_landauPhi
