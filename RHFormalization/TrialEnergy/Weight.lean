import RHFormalization.TrialEnergy.Compensator

/-!
# Trial energy, piece 3a: P_σ as a positive average of the prime discrepancy

Set φ(x) = e^{−x/2} k_σ(R − x), the weight one prime power at log n = x carries in P_σ(R).
Then −φ′(x) = e^{−x/2} (k_σ(R−x)/2 + 2σ E (1 − E)) with E = e^{−σ(R−x)}, which is
nonnegative for x ≤ R and at most e^{−x/2} (1+σ)/2.

Integrating by parts against e^x turns the compensator into
  C_σ(R) = ∫₀^R e^x (−φ′(x)) dx − k_σ(R),
the "expected" prime contribution under the same weight. Piece 3b does the same for the
prime sum (giving ∫₀^R (−φ′(x)) ψ(e^x) dx), so that
  P_σ(R) = ∫₀^R (−φ′(x)) (ψ(e^x) − e^x) dx + k_σ(R),
and a one-sided bound on ψ(e^x) − e^x bounds P_σ(R) from above.
-/

open MeasureTheory Set intervalIntegral

namespace RHFormalization.TrialEnergy

/-- The weight φ(x) = e^{−x/2} k_σ(R − x). -/
noncomputable def weight (σ R x : ℝ) : ℝ :=
  Real.exp ((-1 / 2 : ℝ) * x) * trialKernel σ (R - x)

/-- Minus the derivative of the weight. -/
noncomputable def negWeightDeriv (σ R x : ℝ) : ℝ :=
  Real.exp ((-1 / 2 : ℝ) * x) * (trialKernel σ (R - x) / 2
    + 2 * σ * Real.exp (-σ * (R - x)) * (1 - Real.exp (-σ * (R - x))))

lemma continuous_negWeightDeriv (σ R : ℝ) : Continuous (negWeightDeriv σ R) := by
  unfold negWeightDeriv trialKernel
  fun_prop

lemma hasDerivAt_weight (σ R x : ℝ) :
    HasDerivAt (weight σ R) (-(negWeightDeriv σ R x)) x := by
  have hA : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-σ * (R - id y)))
      (-(Real.exp (-σ * (R - id x)) * (-σ * -1))) x :=
    ((((hasDerivAt_id x).const_sub R).const_mul (-σ)).exp).const_sub 1
  have hE : HasDerivAt (fun y : ℝ ↦ Real.exp ((-1 / 2 : ℝ) * id y))
      (Real.exp ((-1 / 2 : ℝ) * id x) * ((-1 / 2 : ℝ) * 1)) x :=
    ((hasDerivAt_id x).const_mul (-1 / 2 : ℝ)).exp
  have h := hE.mul (hA.mul hA)
  convert h using 1
  · funext y
    simp only [weight, trialKernel, sq, id, Pi.mul_apply]
  · simp only [negWeightDeriv, trialKernel, id, Pi.mul_apply, sq]
    ring

/-- −φ′ ≥ 0 on x ≤ R. -/
lemma negWeightDeriv_nonneg {σ R x : ℝ} (hσ : 0 ≤ σ) (hx : x ≤ R) :
    0 ≤ negWeightDeriv σ R x := by
  have hE0 : 0 < Real.exp (-σ * (R - x)) := Real.exp_pos _
  have hE1 : Real.exp (-σ * (R - x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  unfold negWeightDeriv trialKernel
  apply mul_nonneg (Real.exp_pos _).le
  have : 0 ≤ 2 * σ * Real.exp (-σ * (R - x)) * (1 - Real.exp (-σ * (R - x))) := by
    apply mul_nonneg (mul_nonneg (by linarith) hE0.le); linarith
  have : 0 ≤ (1 - Real.exp (-σ * (R - x))) ^ 2 / 2 := by positivity
  linarith

/-- −φ′(x) ≤ e^{−x/2} (1+σ)/2 on x ≤ R. -/
lemma negWeightDeriv_le {σ R x : ℝ} (hσ : 0 ≤ σ) (hx : x ≤ R) :
    negWeightDeriv σ R x ≤ Real.exp ((-1 / 2 : ℝ) * x) * ((1 + σ) / 2) := by
  have hE0 : 0 < Real.exp (-σ * (R - x)) := Real.exp_pos _
  have hE1 : Real.exp (-σ * (R - x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  unfold negWeightDeriv trialKernel
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  set E := Real.exp (-σ * (R - x))
  have h1 : (1 - E) ^ 2 ≤ 1 := by nlinarith
  have h2 : E * (1 - E) ≤ 1 / 4 := by nlinarith [sq_nonneg (E - 1 / 2)]
  nlinarith

/-- **The compensator is the expected prime contribution under the weight.**
C_σ(R) = ∫₀^R e^x (−φ′(x)) dx − k_σ(R). -/
lemma compensator_eq_integral_negWeightDeriv (σ R : ℝ) :
    compensator σ R
      = (∫ x in (0 : ℝ)..R, Real.exp x * negWeightDeriv σ R x) - trialKernel σ R := by
  have hibp := integral_mul_deriv_eq_deriv_mul (a := 0) (b := R)
    (u := Real.exp) (u' := Real.exp) (v := weight σ R)
    (v' := fun x ↦ -(negWeightDeriv σ R x))
    (fun x _ ↦ Real.hasDerivAt_exp x) (fun x _ ↦ hasDerivAt_weight σ R x)
    (Real.continuous_exp.intervalIntegrable _ _)
    ((continuous_negWeightDeriv σ R).neg.intervalIntegrable _ _)
  have hw0 : weight σ R 0 = trialKernel σ R := by simp [weight]
  have hwR : weight σ R R = 0 := by simp [weight, trialKernel]
  have hpt : ∀ x : ℝ, Real.exp x * weight σ R x = Real.exp (x / 2) * trialKernel σ (R - x) := by
    intro x
    unfold weight
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [hw0, hwR, hpt, mul_neg, intervalIntegral.integral_neg, Real.exp_zero, mul_zero,
    one_mul] at hibp
  unfold compensator
  linarith

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.hasDerivAt_weight
#print axioms RHFormalization.TrialEnergy.negWeightDeriv_nonneg
#print axioms RHFormalization.TrialEnergy.negWeightDeriv_le
#print axioms RHFormalization.TrialEnergy.compensator_eq_integral_negWeightDeriv
