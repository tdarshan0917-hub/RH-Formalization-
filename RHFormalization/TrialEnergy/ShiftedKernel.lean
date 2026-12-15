import RHFormalization.TrialEnergy.TrialKernel

/-!
# Trial energy, piece 2c: one prime spike

Each prime power n contributes Λ(n) n^{−1/2} k_σ(R − log n) to P_σ(R) once R ≥ log n.
Its Laplace transform is the window's transform shifted by c = log n:

  ∫_{R > c} (1 − e^{−σ(R − c)})² e^{−uR} dR = e^{−uc} · 2σ² / (u (u + σ) (u + 2σ))   (Re u > 0).

With c = log n, e^{−uc} = n^{−u}, so summing over n gives the prime Dirichlet series.
-/

open MeasureTheory Set Complex

namespace RHFormalization.TrialEnergy

/-- **Laplace transform of a shifted window.** -/
lemma laplace_shifted_trialKernel {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 0 < u.re) (c : ℝ) :
    ∫ R in Ioi c, ((trialKernel σ (R - c) : ℝ) : ℂ) * cexp (-u * R)
      = cexp (-u * c) * (2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ))) := by
  have h1 : (-u).re < 0 := by simp; linarith
  have h2 : (-(u + σ)).re < 0 := by simp; linarith
  have h3 : (-(u + 2 * σ)).re < 0 := by simp; linarith
  have hu0 : u ≠ 0 := by
    intro h; rw [h] at hu; simp at hu
  have hu1 : u + σ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hu2 : u + 2 * σ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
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
  simp_rw [hpt]
  have i1 := integrableOn_exp_mul_complex_Ioi h1 c
  have i2 := (integrableOn_exp_mul_complex_Ioi h2 c).const_mul (2 * cexp ((σ : ℂ) * c))
  have i3 := (integrableOn_exp_mul_complex_Ioi h3 c).const_mul (cexp (2 * (σ : ℂ) * c))
  have i12 : IntegrableOn (fun R : ℝ ↦ cexp (-u * R)
      - 2 * cexp ((σ : ℂ) * c) * cexp (-(u + σ) * R)) (Ioi c) := i1.sub i2
  rw [integral_add i12 i3, integral_sub i1 i2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_exp_mul_complex_Ioi h1, integral_exp_mul_complex_Ioi h2,
    integral_exp_mul_complex_Ioi h3]
  simp only [neg_div_neg_eq]
  have hA : cexp ((σ : ℂ) * c) * cexp (-(u + σ) * c) = cexp (-u * c) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hB : cexp (2 * (σ : ℂ) * c) * cexp (-(u + 2 * σ) * c) = cexp (-u * c) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hM : 1 / u - 2 / (u + σ) + 1 / (u + 2 * σ)
      = 2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ)) := by
    field_simp
    ring
  rw [← hM]
  linear_combination (-2 / (u + σ)) * hA + (1 / (u + 2 * σ)) * hB

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.laplace_shifted_trialKernel
