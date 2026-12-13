import PrimeNumberTheoremAnd.ZetaBounds

/-!
# ζ is negative on the real interval (0, 1)

First piece of the trial-energy criterion (Landau's lemma needs that ζ has no real zeros
in (1/2, 1)). Proof from PNT+'s strip formula `riemannZeta0` with N = 1:

  ζ(x) = 1/2 − 1/(1 − x) + x · ∫_{t > 1} (⌊t⌋ + 1/2 − t) t^{−x−1} dt,

with |⌊t⌋ + 1/2 − t| ≤ 1/2 and ∫_{t > 1} t^{−x−1} dt = 1/x, so ζ(x) ≤ 1 − 1/(1 − x) < 0.
-/

open MeasureTheory Set Complex

namespace RHFormalization.TrialEnergy

lemma norm_sawtooth_le (t : ℝ) : ‖((⌊t⌋ : ℂ) + 1 / 2 - (t : ℂ))‖ ≤ 1 / 2 := by
  have h : ((⌊t⌋ : ℂ) + 1 / 2 - (t : ℂ)) = (((⌊t⌋ : ℝ) + 1 / 2 - t : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]

lemma norm_integral_sawtooth_le {x : ℝ} (hx : 0 < x) :
    ‖∫ t in Ioi ((1 : ℕ) : ℝ), (⌊t⌋ + 1 / 2 - t) * (t : ℂ) ^ (-((x : ℂ) + 1))‖
      ≤ 1 / (2 * x) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(x + 1))) (Ioi ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  calc ‖∫ t in Ioi ((1 : ℕ) : ℝ), (⌊t⌋ + 1 / 2 - t) * (t : ℂ) ^ (-((x : ℂ) + 1))‖
      ≤ ∫ t in Ioi ((1 : ℕ) : ℝ), (1 / 2) * t ^ (-(x + 1)) := by
        refine norm_integral_le_of_norm_le (hint.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Nat.cast_one, mem_Ioi] at ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
        have hre : (-((x : ℂ) + 1)).re = -(x + 1) := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (norm_sawtooth_le t)
          (Real.rpow_nonneg (by linarith) _)
    _ = 1 / (2 * x) := by
        rw [integral_const_mul, Nat.cast_one, integral_Ioi_rpow_of_lt (by linarith) one_pos,
          Real.one_rpow, show -(x + 1) + 1 = -x by ring, neg_div_neg_eq]
        ring

/-- The strip formula at N = 1, evaluated at a real point of (0, 1). -/
lemma riemannZeta_eq_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    riemannZeta x = (((1 / 2 - 1 / (1 - x)) : ℝ) : ℂ)
      + (x : ℂ) * ∫ t in Ioi ((1 : ℕ) : ℝ), (⌊t⌋ + 1 / 2 - t) * (t : ℂ) ^ (-((x : ℂ) + 1)) := by
  have hre : (0 : ℝ) < (x : ℂ).re := by simpa using hx0
  have hne : (x : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hx0' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  rw [← Zeta0EqZeta one_pos hre hne, riemannZeta0_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one,
    Complex.zero_cpow hx0', Complex.one_cpow, div_zero, div_one, zero_add]
  push_cast
  ring

lemma re_ofReal_mul_le {x : ℝ} (hx : 0 < x) {J : ℂ} (hJ : ‖J‖ ≤ 1 / (2 * x)) :
    ((x : ℂ) * J).re ≤ 1 / 2 := by
  calc ((x : ℂ) * J).re ≤ ‖(x : ℂ) * J‖ := Complex.re_le_norm _
    _ = x * ‖J‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
    _ ≤ x * (1 / (2 * x)) := by gcongr
    _ = 1 / 2 := by
        rw [mul_one_div, div_eq_iff (by positivity)]
        ring

/-- **ζ(x) has negative real part for real x in (0, 1).** -/
theorem riemannZeta_re_neg_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (riemannZeta x).re < 0 := by
  rw [riemannZeta_eq_of_mem_Ioo hx0 hx1, Complex.add_re, Complex.ofReal_re]
  have h1 := re_ofReal_mul_le hx0 (norm_integral_sawtooth_le hx0)
  have h2 : 1 < 1 / (1 - x) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  linarith

/-- **ζ has no zeros on the real interval (0, 1).** -/
theorem riemannZeta_ne_zero_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    riemannZeta x ≠ 0 := by
  intro h
  have := riemannZeta_re_neg_of_mem_Ioo hx0 hx1
  rw [h] at this
  simp at this

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.riemannZeta_re_neg_of_mem_Ioo
#print axioms RHFormalization.TrialEnergy.riemannZeta_ne_zero_of_mem_Ioo
