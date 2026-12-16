import RHFormalization.TrialEnergy.PrimeLaplace

/-!
# Trial energy, piece 2d-iv: the prime part is integrable

For each R only finitely many spikes are nonzero (n ≤ e^R), so Σ_n spike_σ(n, R) is a genuine
finite sum and a pointwise limit of measurable partial sums. Its integral against e^{−Re(u) R}
is bounded by the summable series of spike integrals, so for Re u > 1/2 the prime part times
e^{−uR} is integrable on (0, ∞). This is what lets P_σ = (prime part) − (compensator) be
integrated term by term.
-/

open MeasureTheory Set Complex ArithmeticFunction Filter Topology

namespace RHFormalization.TrialEnergy

lemma spike_eq_zero_of_not_mem (σ R : ℝ) (n : ℕ)
    (hn : n ∉ Finset.range (⌊Real.exp R⌋₊ + 1)) : spike σ n R = 0 := by
  rw [Finset.mem_range, not_lt] at hn
  have hfl : ⌊Real.exp R⌋₊ < n := by omega
  have hgt : Real.exp R < n := Nat.lt_of_floor_lt hfl
  have hpos : (0 : ℝ) < n := lt_trans (Real.exp_pos R) hgt
  have hlog : R < Real.log n := (Real.lt_log_iff_exp_lt hpos).mpr hgt
  unfold spike
  rw [Set.indicator_apply, if_neg (by simp only [mem_Ioi, not_lt]; exact hlog.le)]

lemma hasSum_spike (σ R : ℝ) :
    HasSum (fun n ↦ spike σ n R) (∑ n ∈ Finset.range (⌊Real.exp R⌋₊ + 1), spike σ n R) :=
  hasSum_sum_of_ne_finset_zero (fun n hn ↦ spike_eq_zero_of_not_mem σ R n hn)

lemma summable_spike (σ R : ℝ) : Summable (fun n ↦ spike σ n R) :=
  (hasSum_spike σ R).summable

lemma measurable_spike (σ : ℝ) (n : ℕ) : Measurable (spike σ n) := by
  unfold spike
  refine Measurable.indicator ?_ measurableSet_Ioi
  apply Continuous.measurable
  unfold trialKernel
  fun_prop

lemma aestronglyMeasurable_tsum_spike (σ : ℝ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun R ↦ ∑' n, spike σ n R) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N R ↦ ∑ n ∈ Finset.range N, spike σ n R) (fun N ↦ ?_) ?_
  · exact (Finset.measurable_sum _ (fun n _ ↦ measurable_spike σ n)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun R ↦ (summable_spike σ R).hasSum.tendsto_sum_nat)

lemma summable_integral_norm_spike {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 1 / 2 < u.re) :
    Summable fun n : ℕ ↦
      ∫ R in Ioi (0 : ℝ), ‖((spike σ n R : ℝ) : ℂ) * cexp (-u * R)‖ := by
  have hu0 : 0 < u.re := by linarith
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

/-- **The prime part times e^{−uR} is integrable on (0, ∞)** for Re u > 1/2. -/
lemma integrableOn_tsum_spike {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 1 / 2 < u.re) :
    IntegrableOn (fun R : ℝ ↦ ((∑' n, spike σ n R : ℝ) : ℂ) * cexp (-u * R)) (Ioi 0) := by
  have hu0 : 0 < u.re := by linarith
  have hexp : Continuous fun R : ℝ ↦ Real.exp (-u.re * R) := by fun_prop
  have hnn : ∀ n R, 0 ≤ spike σ n R * Real.exp (-u.re * R) :=
    fun n R ↦ mul_nonneg (spike_nonneg σ n R) (Real.exp_pos _).le
  have hh : ∀ n, IntegrableOn (fun R : ℝ ↦ spike σ n R * Real.exp (-u.re * R)) (Ioi 0) := by
    intro n
    have h1 : IntegrableOn (fun R : ℝ ↦ ‖((spike σ n R : ℝ) : ℂ) * cexp (-u * R)‖) (Ioi 0) :=
      Integrable.norm (integrableOn_spike hσ hu0 n)
    exact h1.congr_fun (fun R _ ↦ norm_spike_integrand σ u n R) measurableSet_Ioi
  have hs : Summable fun n ↦ ∫ R in Ioi (0 : ℝ), spike σ n R * Real.exp (-u.re * R) := by
    have := summable_integral_norm_spike hσ hu
    simp_rw [norm_spike_integrand] at this
    exact this
  have hg : IntegrableOn (fun R : ℝ ↦ (∑' n, spike σ n R) * Real.exp (-u.re * R)) (Ioi 0) := by
    refine ⟨(aestronglyMeasurable_tsum_spike σ _).mul hexp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun R ↦
      mul_nonneg (tsum_nonneg (fun n ↦ spike_nonneg σ n R)) (Real.exp_pos _).le))]
    have e1 : ∀ R : ℝ, ENNReal.ofReal ((∑' n, spike σ n R) * Real.exp (-u.re * R))
        = ∑' n, ENNReal.ofReal (spike σ n R * Real.exp (-u.re * R)) := by
      intro R
      rw [← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hnn n R)
        ((summable_spike σ R).mul_right _)]
    simp_rw [e1]
    have hm : ∀ n : ℕ, AEMeasurable
        (fun R : ℝ ↦ ENNReal.ofReal (spike σ n R * Real.exp (-u.re * R)))
        (volume.restrict (Ioi (0 : ℝ))) := fun n ↦
      ((measurable_spike σ n).mul hexp.measurable).ennreal_ofReal.aemeasurable
    rw [lintegral_tsum hm]
    have e2 : ∀ n, ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (spike σ n R * Real.exp (-u.re * R))
        = ENNReal.ofReal (∫ R in Ioi (0 : ℝ), spike σ n R * Real.exp (-u.re * R)) := by
      intro n
      rw [ofReal_integral_eq_lintegral_ofReal (hh n)
        (Filter.Eventually.of_forall (fun R ↦ hnn n R))]
    simp_rw [e2]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ integral_nonneg (fun R ↦ hnn n R)) hs]
    exact ENNReal.ofReal_lt_top
  refine Integrable.mono' hg ?_ ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_tsum_spike σ _)).mul
      (by fun_prop : Continuous fun R : ℝ ↦ cexp (-u * R)).aestronglyMeasurable
  · filter_upwards with R
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg (fun n ↦ spike_nonneg σ n R)), Complex.norm_exp]
    apply le_of_eq
    congr 2
    rw [Complex.mul_re]
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im]
    ring

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.aestronglyMeasurable_tsum_spike
#print axioms RHFormalization.TrialEnergy.integrableOn_tsum_spike
