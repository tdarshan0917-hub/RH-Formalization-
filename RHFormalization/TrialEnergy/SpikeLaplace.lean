import RHFormalization.TrialEnergy.Spikes
import RHFormalization.TrialEnergy.ShiftedKernel

/-!
# Trial energy, piece 2d-ii: the transform of each spike

For n ≥ 1 and Re u > 0, the spike of n is integrable against e^{−uR} on (0, ∞), and

  ∫₀^∞ spike_σ(n, R) e^{−uR} dR = Λ(n) n^{−1/2} · e^{−u log n} · 2σ² / (u (u + σ) (u + 2σ)).
-/

open MeasureTheory Set Complex ArithmeticFunction

namespace RHFormalization.TrialEnergy

/-- The shifted window times e^{−uR} is integrable on (c, ∞). -/
lemma integrableOn_shifted_trialKernel {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 0 < u.re) (c : ℝ) :
    IntegrableOn (fun R : ℝ ↦ ((trialKernel σ (R - c) : ℝ) : ℂ) * cexp (-u * R)) (Ioi c) := by
  have h1 : (-u).re < 0 := by simp; linarith
  have h2 : (-(u + σ)).re < 0 := by simp; linarith
  have h3 : (-(u + 2 * σ)).re < 0 := by simp; linarith
  have hpt : ∀ R : ℝ, ((trialKernel σ (R - c) : ℝ) : ℂ) * cexp (-u * R)
      = cexp (-u * R) - 2 * cexp ((σ : ℂ) * c) * cexp (-(u + σ) * R)
        + cexp (2 * (σ : ℂ) * c) * cexp (-(u + 2 * σ) * R) := by
    intro R
    simp only [trialKernel]
    push_cast
    have e1 : cexp (-(σ : ℂ) * ((R : ℂ) - c)) = cexp ((σ : ℂ) * c) * cexp (-(σ : ℂ) * R) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e2 : cexp (-(u + σ) * R) = cexp (-(σ : ℂ) * R) * cexp (-u * R) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e3 : cexp (-(u + 2 * σ) * R)
        = cexp (-(σ : ℂ) * R) * cexp (-(σ : ℂ) * R) * cexp (-u * R) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have e4 : cexp (2 * (σ : ℂ) * c) = cexp ((σ : ℂ) * c) * cexp ((σ : ℂ) * c) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [e1, e2, e3, e4]
    ring
  have i1 := integrableOn_exp_mul_complex_Ioi h1 c
  have i2 := (integrableOn_exp_mul_complex_Ioi h2 c).const_mul (2 * cexp ((σ : ℂ) * c))
  have i3 := (integrableOn_exp_mul_complex_Ioi h3 c).const_mul (cexp (2 * (σ : ℂ) * c))
  have heq : (fun R : ℝ ↦ ((trialKernel σ (R - c) : ℝ) : ℂ) * cexp (-u * R))
      = fun R : ℝ ↦ cexp (-u * R) - 2 * cexp ((σ : ℂ) * c) * cexp (-(u + σ) * R)
        + cexp (2 * (σ : ℂ) * c) * cexp (-(u + 2 * σ) * R) := funext hpt
  rw [heq]
  exact (i1.sub i2).add i3

/-- The spike of n, times e^{−uR}, as an indicator on (log n, ∞). -/
lemma spike_mul_exp_eq_indicator (σ : ℝ) (u : ℂ) (n : ℕ) :
    (fun R : ℝ ↦ ((spike σ n R : ℝ) : ℂ) * cexp (-u * R))
      = (Ioi (Real.log n)).indicator (fun R : ℝ ↦
          (((Λ n : ℝ) : ℂ) / ((Real.sqrt n : ℝ) : ℂ))
            * (((trialKernel σ (R - Real.log n) : ℝ) : ℂ) * cexp (-u * R))) := by
  funext R
  simp only [spike]
  by_cases h : R ∈ Ioi (Real.log n)
  · simp [h, mul_assoc]
  · simp [h]

/-- **Each spike is integrable against e^{−uR} on (0, ∞).** -/
lemma integrableOn_spike {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 0 < u.re) (n : ℕ) :
    IntegrableOn (fun R : ℝ ↦ ((spike σ n R : ℝ) : ℂ) * cexp (-u * R)) (Ioi 0) := by
  rw [spike_mul_exp_eq_indicator, IntegrableOn, integrable_indicator_iff measurableSet_Ioi,
    IntegrableOn, Measure.restrict_restrict measurableSet_Ioi]
  have hb : IntegrableOn (fun R : ℝ ↦ (((Λ n : ℝ) : ℂ) / ((Real.sqrt n : ℝ) : ℂ))
      * (((trialKernel σ (R - Real.log n) : ℝ) : ℂ) * cexp (-u * R))) (Ioi (Real.log n)) :=
    (integrableOn_shifted_trialKernel hσ hu (Real.log n)).const_mul _
  exact hb.mono_set inter_subset_left

/-- **The transform of one spike.** -/
lemma laplace_spike {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 0 < u.re) (n : ℕ) (hn : 1 ≤ n) :
    ∫ R in Ioi (0 : ℝ), ((spike σ n R : ℝ) : ℂ) * cexp (-u * R)
      = (((Λ n : ℝ) : ℂ) / ((Real.sqrt n : ℝ) : ℂ))
        * (cexp (-u * Real.log n) * (2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ)))) := by
  have hc : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [spike_mul_exp_eq_indicator, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
    sup_eq_right.mpr hc, MeasureTheory.integral_const_mul,
    laplace_shifted_trialKernel hσ hu (Real.log n)]

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.integrableOn_spike
#print axioms RHFormalization.TrialEnergy.laplace_spike
