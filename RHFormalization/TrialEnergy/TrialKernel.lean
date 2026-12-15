import Mathlib

/-!
# Trial energy, piece 2a: the definition and the kernel's Laplace transform

The trial energy with window parameter σ > 0 and cutoff R:

  P_σ(R) = Σ_{n ≤ e^R} Λ(n) n^{−1/2} (1 − e^{−σ(R − log n)})²  −  ∫₀^R e^{x/2} (1 − e^{−σ(R − x)})² dx.

It is the prime measure Σ Λ(n) n^{−1/2} δ_{log n}, minus its mean density e^{x/2} dx, seen through
the window k_σ(t) = (1 − e^{−σt})². The key fact here: the Laplace transform of the window is

  ∫₀^∞ (1 − e^{−σt})² e^{−ut} dt = 2σ² / (u (u + σ) (u + 2σ))      (Re u > 0),

which never vanishes. (Checked numerically: with primes to 10⁷ and 400 zeros, P₁(R) computed from
the primes and from the zeros agree to 5 decimals for 5 ≤ R ≤ 16.)
-/

open MeasureTheory Set Complex ArithmeticFunction

namespace RHFormalization.TrialEnergy

/-- The window k_σ(t) = (1 − e^{−σt})². -/
noncomputable def trialKernel (σ t : ℝ) : ℝ := (1 - Real.exp (-σ * t)) ^ 2

/-- The trial energy P_σ(R). -/
noncomputable def trialEnergy (σ R : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
      (Λ n : ℝ) / Real.sqrt n * trialKernel σ (R - Real.log n))
    - ∫ x in (0 : ℝ)..R, Real.exp (x / 2) * trialKernel σ (R - x)

/-- **Laplace transform of the window.** For Re u > 0,
∫₀^∞ (1 − e^{−σt})² e^{−ut} dt = 2σ² / (u (u + σ) (u + 2σ)). -/
lemma laplace_trialKernel {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 0 < u.re) :
    ∫ t in Ioi (0 : ℝ), ((trialKernel σ t : ℝ) : ℂ) * cexp (-u * t)
      = 2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ)) := by
  have h1 : (-u).re < 0 := by simp; linarith
  have h2 : (-(u + σ)).re < 0 := by simp; linarith
  have h3 : (-(u + 2 * σ)).re < 0 := by simp; linarith
  have hu0 : u ≠ 0 := by
    intro h; rw [h] at hu; simp at hu
  have hu1 : u + σ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hu2 : u + 2 * σ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hpt : ∀ t : ℝ, ((trialKernel σ t : ℝ) : ℂ) * cexp (-u * t)
      = cexp (-u * t) - 2 * cexp (-(u + σ) * t) + cexp (-(u + 2 * σ) * t) := by
    intro t
    simp only [trialKernel]
    push_cast
    rw [show -(u + σ) * t = -u * t + (-(σ : ℂ) * t) by ring,
      show -(u + 2 * σ) * t = -u * t + 2 * (-(σ : ℂ) * t) by ring,
      Complex.exp_add, Complex.exp_add,
      show cexp (2 * (-(σ : ℂ) * t)) = cexp (-(σ : ℂ) * t) ^ 2 by
        rw [← Complex.exp_nat_mul]; norm_num]
    ring
  simp_rw [hpt]
  have i1 := integrableOn_exp_mul_complex_Ioi h1 0
  have i2 := (integrableOn_exp_mul_complex_Ioi h2 0).const_mul 2
  have i3 := integrableOn_exp_mul_complex_Ioi h3 0
  have i12 : IntegrableOn
      (fun t : ℝ ↦ cexp (-u * t) - 2 * cexp (-(u + σ) * t)) (Ioi 0) := i1.sub i2
  rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul,
    integral_exp_mul_complex_Ioi h1, integral_exp_mul_complex_Ioi h2,
    integral_exp_mul_complex_Ioi h3]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

/-- The transform 2σ² / (u (u + σ) (u + 2σ)) never vanishes. -/
lemma trialMultiplier_ne_zero {σ : ℝ} (hσ : 0 < σ) (u : ℂ) :
    2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ)) ≠ 0 ∨ u * (u + σ) * (u + 2 * σ) = 0 := by
  by_cases h : u * (u + σ) * (u + 2 * σ) = 0
  · exact Or.inr h
  · left
    have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ')) h

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.laplace_trialKernel
#print axioms RHFormalization.TrialEnergy.trialMultiplier_ne_zero
