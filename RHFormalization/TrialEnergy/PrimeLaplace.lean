import RHFormalization.TrialEnergy.SpikeLaplace

/-!
# Trial energy, piece 2d-iii: summing the spikes

For Re u > 1/2 the transforms of the spikes are absolutely summable (they are dominated by the
von Mangoldt Dirichlet series at Re s = Re u + 1/2 > 1), so the infinite sum and the integral can
be swapped:

  ∫₀^∞ (Σ_n spike_σ(n, R)) e^{−uR} dR = Σ_n Λ(n) n^{−1/2} e^{−u log n} · 2σ² / (u (u+σ) (u+2σ)).
-/

open MeasureTheory Set Complex ArithmeticFunction

namespace RHFormalization.TrialEnergy

lemma spike_nonneg (σ : ℝ) (n : ℕ) (R : ℝ) : 0 ≤ spike σ n R := by
  unfold spike
  apply Set.indicator_nonneg
  intro R _
  exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (by unfold trialKernel; positivity)

/-- The spike transform, for every n (both sides vanish at n = 0). -/
lemma laplace_spike_all {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 0 < u.re) (n : ℕ) :
    ∫ R in Ioi (0 : ℝ), ((spike σ n R : ℝ) : ℂ) * cexp (-u * R)
      = (((Λ n : ℝ) : ℂ) / ((Real.sqrt n : ℝ) : ℂ))
        * (cexp (-u * Real.log n) * (2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ)))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spike]
  · exact laplace_spike hσ hu n hn

lemma norm_spike_integrand (σ : ℝ) (u : ℂ) (n : ℕ) (R : ℝ) :
    ‖((spike σ n R : ℝ) : ℂ) * cexp (-u * R)‖ = spike σ n R * Real.exp (-u.re * R) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (spike_nonneg σ n R), Complex.norm_exp]
  simp [Complex.mul_re]

/-- The integral of the norm of a spike integrand is the norm of a real spike transform. -/
lemma integral_norm_spike {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 0 < u.re) (n : ℕ) :
    ∫ R in Ioi (0 : ℝ), ‖((spike σ n R : ℝ) : ℂ) * cexp (-u * R)‖
      = ‖(((Λ n : ℝ) : ℂ) / ((Real.sqrt n : ℝ) : ℂ))
          * (cexp (-(u.re : ℂ) * Real.log n)
            * (2 * (σ : ℂ) ^ 2 / ((u.re : ℂ) * ((u.re : ℂ) + σ) * ((u.re : ℂ) + 2 * σ))))‖ := by
  have hre : 0 < (u.re : ℂ).re := by simpa using hu
  rw [← laplace_spike_all hσ hre n]
  have hG : ∀ R : ℝ, ((spike σ n R : ℝ) : ℂ) * cexp (-(u.re : ℂ) * R)
      = ((spike σ n R * Real.exp (-u.re * R) : ℝ) : ℂ) := by
    intro R
    first
      | (push_cast; ring)
      | push_cast
      | simp
  simp_rw [norm_spike_integrand, hG]
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg (fun R ↦ mul_nonneg (spike_nonneg σ n R) (Real.exp_pos _).le))]

/-- Λ(n) n^{−1/2} e^{−a log n} is summable for a > 1/2. -/
lemma summable_spike_bound {a : ℝ} (ha : 1 / 2 < a) :
    Summable fun n : ℕ ↦ (Λ n : ℝ) / Real.sqrt n * Real.exp (-a * Real.log n) := by
  have hs : 1 < (((a + 1 / 2 : ℝ)) : ℂ).re := by simp; linarith
  refine (Summable.norm (LSeriesSummable_vonMangoldt hs)).congr (fun n ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [LSeries.norm_term_eq, if_neg hn.ne']
    simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg]
    have e1 : (n : ℝ) ^ (a + 1 / 2) = Real.exp (a * Real.log n) * Real.sqrt n := by
      rw [Real.rpow_add hn', Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn' a,
        mul_comm (Real.log n) a]
    have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
    rw [e1, show -a * Real.log n = -(a * Real.log n) by ring, Real.exp_neg]
    field_simp

/-- **The transform of the full prime part.** For Re u > 1/2,
∫₀^∞ Σ_n spike_σ(n, R) e^{−uR} dR = Σ_n Λ(n) n^{−1/2} e^{−u log n} · M_σ(u). -/
lemma laplace_primePart {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 1 / 2 < u.re) :
    ∫ R in Ioi (0 : ℝ), ∑' n, ((spike σ n R : ℝ) : ℂ) * cexp (-u * R)
      = ∑' n, (((Λ n : ℝ) : ℂ) / ((Real.sqrt n : ℝ) : ℂ))
          * (cexp (-u * Real.log n) * (2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ)))) := by
  have hu0 : 0 < u.re := by linarith
  have hsum : Summable fun n : ℕ ↦
      ∫ R in Ioi (0 : ℝ), ‖((spike σ n R : ℝ) : ℂ) * cexp (-u * R)‖ := by
    simp_rw [integral_norm_spike hσ hu0]
    set K : ℝ := ‖2 * (σ : ℂ) ^ 2 / ((u.re : ℂ) * ((u.re : ℂ) + σ) * ((u.re : ℂ) + 2 * σ))‖
    refine ((summable_spike_bound hu).mul_right K).congr (fun n ↦ ?_)
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_exp,
      Real.norm_of_nonneg vonMangoldt_nonneg, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hre : (-(u.re : ℂ) * ((Real.log n : ℝ) : ℂ)).re = -u.re * Real.log n := by
      rw [Complex.mul_re]
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im]
      ring
    rw [hre]
    ring
  have key := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n R ↦ ((spike σ n R : ℝ) : ℂ) * cexp (-u * R))
    (fun n ↦ integrableOn_spike hσ hu0 n) hsum
  rw [← key]
  congr 1
  funext n
  exact laplace_spike_all hσ hu0 n

/-- Moving the cast and the exponential inside the sum of spikes. -/
lemma ofReal_tsum_spike_mul (σ : ℝ) (u : ℂ) (R : ℝ) :
    ((∑' n, spike σ n R : ℝ) : ℂ) * cexp (-u * R)
      = ∑' n, ((spike σ n R : ℝ) : ℂ) * cexp (-u * R) := by
  rw [Complex.ofReal_tsum, ← tsum_mul_right]

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.summable_spike_bound
#print axioms RHFormalization.TrialEnergy.laplace_primePart
#print axioms RHFormalization.TrialEnergy.ofReal_tsum_spike_mul
