import RHFormalization.TrialEnergy.PsiBound
import RHFormalization.TrialEnergy.PrimeIntegrable

/-!
# Trial energy, piece 4b-1: Landau's input function is measurable and O(e^v)

Landau's lemma (vendored `IsPolar.landau`) is applied to E(v) = P_σ(v) e^{−v/2}: then
∫₀^∞ E(v) e^{(1−s)v} dv is the transform of P_σ at u = s − 1/2, which piece 2 identified
with M_σ(s − 1/2)(−ζ′/ζ(s) − 1/(s − 1)). This file supplies the first two hypotheses of
`IsPolar`: E is measurable, and |E(v)| ≤ 4 e^v for v ≥ 0.
-/

open MeasureTheory Set Filter Topology ArithmeticFunction Complex

namespace RHFormalization.TrialEnergy

/-- Landau's input function E(v) = P_σ(v) e^{−v/2}. -/
noncomputable def landauE (σ v : ℝ) : ℝ := trialEnergy σ v * Real.exp (-(v / 2))

lemma measurable_tsum_spike (σ : ℝ) : Measurable (fun R ↦ ∑' n, spike σ n R) :=
  measurable_of_tendsto_metrizable (f := fun N R ↦ ∑ n ∈ Finset.range N, spike σ n R)
    (fun N ↦ Finset.measurable_sum _ (fun n _ ↦ measurable_spike σ n))
    (tendsto_pi_nhds.mpr (fun R ↦ (summable_spike σ R).hasSum.tendsto_sum_nat))

lemma continuous_compensator {σ : ℝ} (hσ : 0 < σ) : Continuous (compensator σ) := by
  have h : (fun R ↦ compensator σ R) = fun R ↦ (((compensator σ R : ℝ) : ℂ)).re := by
    funext R; rw [Complex.ofReal_re]
  show Continuous (fun R ↦ compensator σ R)
  rw [h]
  simp_rw [compensator_eq hσ]
  exact Complex.continuous_re.comp (by fun_prop)

lemma measurable_trialEnergy {σ : ℝ} (hσ : 0 < σ) : Measurable (trialEnergy σ) := by
  have h : trialEnergy σ = fun R ↦ (∑' n, spike σ n R) - compensator σ R := by
    funext R
    simp only [trialEnergy_eq_tsum_spike, compensator]
  rw [h]
  exact (measurable_tsum_spike σ).sub (continuous_compensator hσ).measurable

lemma measurable_landauE {σ : ℝ} (hσ : 0 < σ) : Measurable (landauE σ) :=
  (measurable_trialEnergy hσ).mul
    (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-(v / 2))).measurable

lemma primePart_nonneg (σ v : ℝ) :
    0 ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊,
      (Λ n : ℝ) / Real.sqrt n * trialKernel σ (v - Real.log n) := by
  apply Finset.sum_nonneg
  intro n _
  apply mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))
  unfold trialKernel
  positivity

lemma primePart_le {σ v : ℝ} (hσ : 0 ≤ σ) (hv : 0 ≤ v) :
    (∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊,
      (Λ n : ℝ) / Real.sqrt n * trialKernel σ (v - Real.log n)) ≤ v * Real.exp v := by
  calc (∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊,
          (Λ n : ℝ) / Real.sqrt n * trialKernel σ (v - Real.log n))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, v := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨h0, hR⟩ := log_mem_of_mem_Icc hn
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hk1 := trialKernel_le_one (σ := σ) (R := v - Real.log n) hσ (by linarith)
        have hΛ : (Λ n : ℝ) ≤ Real.log n := vonMangoldt_le_log
        have hΛ0 : (0 : ℝ) ≤ Λ n := vonMangoldt_nonneg
        have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr h1
        have hdiv : (Λ n : ℝ) / Real.sqrt n ≤ Λ n := div_le_self hΛ0 hs
        have hdiv0 : 0 ≤ (Λ n : ℝ) / Real.sqrt n := div_nonneg hΛ0 (Real.sqrt_nonneg _)
        calc (Λ n : ℝ) / Real.sqrt n * trialKernel σ (v - Real.log n)
            ≤ (Λ n : ℝ) / Real.sqrt n * 1 := mul_le_mul_of_nonneg_left hk1 hdiv0
          _ ≤ v := by linarith
    _ = (⌊Real.exp v⌋₊ : ℝ) * v := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp
    _ ≤ Real.exp v * v := mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos v).le) hv
    _ = v * Real.exp v := mul_comm _ _

lemma compensator_nonneg {σ v : ℝ} (hσ : 0 ≤ σ) (hv : 0 ≤ v) : 0 ≤ compensator σ v := by
  unfold compensator
  apply intervalIntegral.integral_nonneg hv
  intro x _
  apply mul_nonneg (Real.exp_pos _).le
  unfold trialKernel
  positivity

lemma compensator_le {σ v : ℝ} (hσ : 0 ≤ σ) (hv : 0 ≤ v) :
    compensator σ v ≤ v * Real.exp (v / 2) := by
  have hb : ∀ x ∈ Set.uIoc (0 : ℝ) v,
      ‖Real.exp (x / 2) * trialKernel σ (v - x)‖ ≤ Real.exp (v / 2) := by
    intro x hx
    rw [uIoc_of_le hv] at hx
    have hk0 : 0 ≤ trialKernel σ (v - x) := by unfold trialKernel; positivity
    have hk1 := trialKernel_le_one (σ := σ) (R := v - x) hσ (by linarith [hx.2])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hk0)]
    have he : Real.exp (x / 2) ≤ Real.exp (v / 2) := Real.exp_le_exp.mpr (by linarith [hx.2])
    nlinarith [Real.exp_pos (x / 2)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg hv] at h
  calc compensator σ v ≤ ‖compensator σ v‖ := Real.le_norm_self _
    _ ≤ Real.exp (v / 2) * v := h
    _ = v * Real.exp (v / 2) := mul_comm _ _

/-- **Growth hypothesis for Landau:** |E(v)| ≤ 4 e^v for v ≥ 0. -/
lemma abs_landauE_le {σ v : ℝ} (hσ : 0 < σ) (hv : 0 ≤ v) :
    |landauE σ v| ≤ 4 * Real.exp v := by
  have hP := primePart_le (σ := σ) hσ.le hv
  have hS0 := primePart_nonneg σ v
  have hC0 := compensator_nonneg (σ := σ) hσ.le hv
  have hC1 := compensator_le (σ := σ) hσ.le hv
  have hTE : trialEnergy σ v
      = (∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊,
          (Λ n : ℝ) / Real.sqrt n * trialKernel σ (v - Real.log n)) - compensator σ v := rfl
  have h2 : Real.exp (v / 2) * Real.exp (v / 2) = Real.exp v := by
    rw [← Real.exp_add]; ring_nf
  have hvle : v ≤ 2 * Real.exp (v / 2) := by linarith [Real.add_one_le_exp (v / 2)]
  have hab : Real.exp (v / 2) * Real.exp (-(v / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have ha1 : 1 ≤ Real.exp (v / 2) := Real.one_le_exp (by linarith)
  have hbound : |trialEnergy σ v| ≤ v * Real.exp v + v * Real.exp (v / 2) := by
    rw [hTE]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold landauE
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  set a := Real.exp (v / 2) with ha
  set b := Real.exp (-(v / 2)) with hb
  rw [← h2] at hbound ⊢
  have hb0 : 0 < b := Real.exp_pos _
  calc |trialEnergy σ v| * b ≤ (v * (a * a) + v * a) * b :=
        mul_le_mul_of_nonneg_right hbound hb0.le
    _ = v * a * (a * b) + v * (a * b) := by ring
    _ = v * a + v := by rw [hab]; ring
    _ ≤ 4 * (a * a) := by
        nlinarith [mul_le_mul_of_nonneg_right hvle (by linarith : (0 : ℝ) ≤ a)]

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.measurable_landauE
#print axioms RHFormalization.TrialEnergy.abs_landauE_le
