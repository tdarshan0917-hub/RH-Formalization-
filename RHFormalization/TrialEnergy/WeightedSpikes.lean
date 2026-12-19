import RHFormalization.TrialEnergy.PrimeIntegrable
import RHFormalization.TrialEnergy.TrialLaplace

/-!
# Twisted trial energy, piece T1: prime weights c(n) Λ(n), with |c(n)| ≤ B

The twisted endpoint uses prime-power weights Λ(n)(1 − χ_d(n)) in place of Λ(n). This file
redoes the prime-part transform for an arbitrary bounded real multiplier c : ℕ → ℝ:

  P_{σ,c}(R) = Σ_n c(n) Λ(n) n^{−1/2} k_σ(R − log n) − C_σ(R)

(the compensator C_σ is unchanged), and proves, for Re u > 1/2,

  ∫₀^∞ P_{σ,c}(R) e^{−uR} dR = M_σ(u) · ( Σ c(n) Λ(n) n^{−(u+1/2)} − 1/(u − 1/2) ).

Everything reduces to the untwisted spikes of pieces 2c–2d: the weighted spike is c(n) times the
old one, and |c(n)| ≤ B gives the domination needed for the sum–integral swap.
-/

open MeasureTheory Set Complex ArithmeticFunction Filter Topology

namespace RHFormalization.TrialEnergy

/-- The weighted spike c(n) · spike_σ(n, R). -/
noncomputable def wspike (σ : ℝ) (c : ℕ → ℝ) (n : ℕ) (R : ℝ) : ℝ := c n * spike σ n R

/-- The weighted prime part Σ_n c(n) spike_σ(n, R). -/
noncomputable def weightedPrimePart (σ : ℝ) (c : ℕ → ℝ) (R : ℝ) : ℝ := ∑' n, wspike σ c n R

/-- The twisted trial energy P_{σ,c}(R) = weighted prime part − compensator. -/
noncomputable def twistedEnergy (σ : ℝ) (c : ℕ → ℝ) (R : ℝ) : ℝ :=
  weightedPrimePart σ c R - compensator σ R

lemma wspike_mul_exp (σ : ℝ) (c : ℕ → ℝ) (n : ℕ) (u : ℂ) (R : ℝ) :
    ((wspike σ c n R : ℝ) : ℂ) * cexp (-u * R)
      = (c n : ℂ) * (((spike σ n R : ℝ) : ℂ) * cexp (-u * R)) := by
  unfold wspike
  push_cast
  ring

lemma integrableOn_wspike {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 0 < u.re) (c : ℕ → ℝ) (n : ℕ) :
    IntegrableOn (fun R : ℝ ↦ ((wspike σ c n R : ℝ) : ℂ) * cexp (-u * R)) (Ioi 0) := by
  simp_rw [wspike_mul_exp]
  exact (integrableOn_spike hσ hu n).const_mul _

lemma laplace_wspike_all {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 0 < u.re) (c : ℕ → ℝ) (n : ℕ) :
    ∫ R in Ioi (0 : ℝ), ((wspike σ c n R : ℝ) : ℂ) * cexp (-u * R)
      = (c n : ℂ) * ((((Λ n : ℝ) : ℂ) / ((Real.sqrt n : ℝ) : ℂ))
        * (cexp (-u * Real.log n) * (2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ))))) := by
  simp_rw [wspike_mul_exp]
  rw [MeasureTheory.integral_const_mul, laplace_spike_all hσ hu n]

lemma summable_integral_norm_wspike {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 1 / 2 < u.re)
    {c : ℕ → ℝ} {B : ℝ} (hc : ∀ n, |c n| ≤ B) :
    Summable fun n : ℕ ↦
      ∫ R in Ioi (0 : ℝ), ‖((wspike σ c n R : ℝ) : ℂ) * cexp (-u * R)‖ := by
  refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg (fun R ↦ norm_nonneg _))
    (fun n ↦ ?_) ((summable_integral_norm_spike hσ hu).mul_left B)
  have e : ∀ R : ℝ, ‖((wspike σ c n R : ℝ) : ℂ) * cexp (-u * R)‖
      = |c n| * ‖((spike σ n R : ℝ) : ℂ) * cexp (-u * R)‖ := by
    intro R
    rw [wspike_mul_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_right (hc n) (integral_nonneg (fun R ↦ norm_nonneg _))

/-- **Transform of the weighted prime part** (sum–integral swap). -/
lemma laplace_weightedPrimePart {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 1 / 2 < u.re)
    {c : ℕ → ℝ} {B : ℝ} (hc : ∀ n, |c n| ≤ B) :
    ∫ R in Ioi (0 : ℝ), ∑' n, ((wspike σ c n R : ℝ) : ℂ) * cexp (-u * R)
      = ∑' n, (c n : ℂ) * ((((Λ n : ℝ) : ℂ) / ((Real.sqrt n : ℝ) : ℂ))
          * (cexp (-u * Real.log n) * (2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ))))) := by
  have hu0 : 0 < u.re := by linarith
  have key := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n R ↦ ((wspike σ c n R : ℝ) : ℂ) * cexp (-u * R))
    (fun n ↦ integrableOn_wspike hσ hu0 c n) (summable_integral_norm_wspike hσ hu hc)
  rw [← key]
  congr 1
  funext n
  exact laplace_wspike_all hσ hu0 c n

lemma hasSum_wspike (σ : ℝ) (c : ℕ → ℝ) (R : ℝ) :
    HasSum (fun n ↦ wspike σ c n R)
      (∑ n ∈ Finset.range (⌊Real.exp R⌋₊ + 1), wspike σ c n R) :=
  hasSum_sum_of_ne_finset_zero (fun n hn ↦ by
    unfold wspike
    rw [spike_eq_zero_of_not_mem σ R n hn, mul_zero])

lemma summable_wspike (σ : ℝ) (c : ℕ → ℝ) (R : ℝ) : Summable (fun n ↦ wspike σ c n R) :=
  (hasSum_wspike σ c R).summable

lemma measurable_weightedPrimePart (σ : ℝ) (c : ℕ → ℝ) :
    Measurable (weightedPrimePart σ c) :=
  measurable_of_tendsto_metrizable (f := fun N R ↦ ∑ n ∈ Finset.range N, wspike σ c n R)
    (fun N ↦ Finset.measurable_sum _ (fun n _ ↦ (measurable_spike σ n).const_mul (c n)))
    (tendsto_pi_nhds.mpr (fun R ↦ (summable_wspike σ c R).hasSum.tendsto_sum_nat))

lemma abs_weightedPrimePart_le (σ : ℝ) {c : ℕ → ℝ} {B : ℝ} (hc : ∀ n, |c n| ≤ B) (R : ℝ) :
    |weightedPrimePart σ c R| ≤ B * ∑' n, spike σ n R := by
  unfold weightedPrimePart
  rw [(hasSum_wspike σ c R).tsum_eq, (hasSum_spike σ R).tsum_eq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n _ ↦ ?_))
  unfold wspike
  rw [abs_mul, abs_of_nonneg (spike_nonneg σ n R)]
  exact mul_le_mul_of_nonneg_right (hc n) (spike_nonneg σ n R)

lemma integrableOn_weightedPrimePart {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 1 / 2 < u.re)
    {c : ℕ → ℝ} {B : ℝ} (hc : ∀ n, |c n| ≤ B) :
    IntegrableOn (fun R : ℝ ↦ ((weightedPrimePart σ c R : ℝ) : ℂ) * cexp (-u * R)) (Ioi 0) := by
  have hg := (integrableOn_tsum_spike hσ hu).norm.const_mul B
  refine Integrable.mono' hg ?_ ?_
  · exact (Complex.continuous_ofReal.measurable.comp
      (measurable_weightedPrimePart σ c)).aestronglyMeasurable.mul
      (by fun_prop : Continuous fun R : ℝ ↦ cexp (-u * R)).aestronglyMeasurable
  · filter_upwards with R
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs (weightedPrimePart σ c R),
      Real.norm_of_nonneg (tsum_nonneg (fun n ↦ spike_nonneg σ n R))]
    calc |weightedPrimePart σ c R| * ‖cexp (-u * R)‖
        ≤ (B * ∑' n, spike σ n R) * ‖cexp (-u * R)‖ :=
          mul_le_mul_of_nonneg_right (abs_weightedPrimePart_le σ hc R) (norm_nonneg _)
      _ = B * ((∑' n, spike σ n R) * ‖cexp (-u * R)‖) := by ring

lemma term_weighted (c : ℕ → ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun n ↦ (c n : ℂ) * ((Λ n : ℝ) : ℂ)) s n
      = (c n : ℂ) * LSeries.term (fun n ↦ ((Λ n : ℝ) : ℂ)) s n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_def, LSeries.term_def, if_neg hn.ne', if_neg hn.ne', mul_div_assoc]

/-- **Laplace transform of the twisted trial energy.** For Re u > 1/2 and |c(n)| ≤ B,
∫₀^∞ P_{σ,c}(R) e^{−uR} dR = M_σ(u) · (Σ c(n) Λ(n) n^{−(u+1/2)} − 1/(u − 1/2)). -/
theorem laplace_twistedEnergy {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 1 / 2 < u.re)
    {c : ℕ → ℝ} {B : ℝ} (hc : ∀ n, |c n| ≤ B) :
    ∫ R in Ioi (0 : ℝ), ((twistedEnergy σ c R : ℝ) : ℂ) * cexp (-u * R)
      = 2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ))
          * (LSeries (fun n ↦ (c n : ℂ) * ((Λ n : ℝ) : ℂ)) (u + 1 / 2) - 1 / (u - 1 / 2)) := by
  have hpt : ∀ R : ℝ, ((twistedEnergy σ c R : ℝ) : ℂ) * cexp (-u * R)
      = ((weightedPrimePart σ c R : ℝ) : ℂ) * cexp (-u * R)
        - ((compensator σ R : ℝ) : ℂ) * cexp (-u * R) := by
    intro R
    unfold twistedEnergy
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_sub (integrableOn_weightedPrimePart hσ hu hc) (integrableOn_compensator hσ hu)]
  have hcast : ∀ R : ℝ, ((weightedPrimePart σ c R : ℝ) : ℂ) * cexp (-u * R)
      = ∑' n, ((wspike σ c n R : ℝ) : ℂ) * cexp (-u * R) := by
    intro R
    unfold weightedPrimePart
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
  simp_rw [hcast]
  rw [laplace_weightedPrimePart hσ hu hc, laplace_compensator hσ hu]
  set M : ℂ := 2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ)) with hM
  have hL : ∑' n : ℕ, (c n : ℂ) * ((((Λ n : ℝ) : ℂ) / ((Real.sqrt n : ℝ) : ℂ))
        * (cexp (-u * Real.log n) * M))
      = LSeries (fun n ↦ (c n : ℂ) * ((Λ n : ℝ) : ℂ)) (u + 1 / 2) * M := by
    rw [LSeries, ← tsum_mul_right]
    refine tsum_congr (fun n ↦ ?_)
    rw [primeCoeff_eq_term u M n, term_weighted]
    ring
  rw [hL]
  ring

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.laplace_weightedPrimePart
#print axioms RHFormalization.TrialEnergy.integrableOn_weightedPrimePart
#print axioms RHFormalization.TrialEnergy.laplace_twistedEnergy
