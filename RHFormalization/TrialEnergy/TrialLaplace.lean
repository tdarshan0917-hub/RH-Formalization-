import RHFormalization.TrialEnergy.PrimeIntegrable
import RHFormalization.TrialEnergy.Compensator

/-!
# Trial energy, piece 2d-v: the Laplace transform of P_σ

Combining the prime part (2d-iii, 2d-iv) with the compensator (2b), for Re u > 1/2:

  ∫₀^∞ P_σ(R) e^{−uR} dR = M_σ(u) · ( Σ Λ(n) n^{−(u+1/2)} − 1/(u − 1/2) )
                          = M_σ(u) · ( −ζ′/ζ(u + 1/2) − 1/(u − 1/2) ),

with M_σ(u) = 2σ² / (u (u+σ) (u+2σ)). This is the analytic input for Landau's lemma: the
transform of P_σ is the window multiplier times the regularised log-derivative of ζ.
-/

open MeasureTheory Set Complex ArithmeticFunction

namespace RHFormalization.TrialEnergy

/-- The compensator times e^{−uR} is integrable on (0, ∞) for Re u > 1/2. -/
lemma integrableOn_compensator {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 1 / 2 < u.re) :
    IntegrableOn (fun R : ℝ ↦ ((compensator σ R : ℝ) : ℂ) * cexp (-u * R)) (Ioi 0) := by
  have r1 : (1 / 2 - u).re < 0 := by simp; linarith
  have r2 : (-u).re < 0 := by simp; linarith
  have r3 : (-(σ : ℂ) - u).re < 0 := by simp; linarith
  have r4 : (-(2 * (σ : ℂ)) - u).re < 0 := by simp; linarith
  have hsplit : ∀ a : ℂ, ∀ R : ℝ, cexp ((a - u) * R) = cexp (a * R) * cexp (-u * R) := by
    intro a R; rw [← Complex.exp_add]; congr 1; ring
  have i1 := (integrableOn_exp_mul_complex_Ioi r1 0).const_mul
    (2 - 2 / ((σ : ℂ) + 1 / 2) + 1 / (2 * (σ : ℂ) + 1 / 2))
  have i2 := (integrableOn_exp_mul_complex_Ioi r2 0).const_mul (-2)
  have i3 := (integrableOn_exp_mul_complex_Ioi r3 0).const_mul (2 / ((σ : ℂ) + 1 / 2))
  have i4 := (integrableOn_exp_mul_complex_Ioi r4 0).const_mul (-1 / (2 * (σ : ℂ) + 1 / 2))
  have hi : IntegrableOn (fun R : ℝ ↦
      (2 - 2 / ((σ : ℂ) + 1 / 2) + 1 / (2 * (σ : ℂ) + 1 / 2)) * cexp ((1 / 2 - u) * R)
      + (-2) * cexp (-u * R)
      + (2 / ((σ : ℂ) + 1 / 2)) * cexp ((-(σ : ℂ) - u) * R)
      + (-1 / (2 * (σ : ℂ) + 1 / 2)) * cexp ((-(2 * (σ : ℂ)) - u) * R)) (Ioi 0) :=
    ((i1.add i2).add i3).add i4
  refine hi.congr_fun (fun R _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [compensator_eq hσ R, hsplit (1 / 2) R, hsplit (-(σ : ℂ)) R, hsplit (-(2 * (σ : ℂ))) R]
  ring

/-- Each prime-part coefficient is the corresponding term of the L-series of Λ at u + 1/2. -/
lemma primeCoeff_eq_term (u M : ℂ) (n : ℕ) :
    (((Λ n : ℝ) : ℂ) / ((Real.sqrt n : ℝ) : ℂ)) * (cexp (-u * Real.log n) * M)
      = LSeries.term (fun n ↦ ((Λ n : ℝ) : ℂ)) (u + 1 / 2) n * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_def, if_neg hn.ne']
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hsq : ((Real.sqrt n : ℝ) : ℂ) = (n : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      norm_num
    have hexp : cexp (-u * ((Real.log n : ℝ) : ℂ)) = (n : ℂ) ^ (-u) := by
      rw [Complex.cpow_def_of_ne_zero hn0, Complex.natCast_log]
      congr 1
      ring
    rw [hsq, hexp, Complex.cpow_add _ _ hn0, Complex.cpow_neg]
    ring

/-- **Laplace transform of the trial energy**, Dirichlet-series form. For Re u > 1/2,
∫₀^∞ P_σ(R) e^{−uR} dR = M_σ(u) · (Σ Λ(n) n^{−(u+1/2)} − 1/(u − 1/2)). -/
theorem laplace_trialEnergy {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 1 / 2 < u.re) :
    ∫ R in Ioi (0 : ℝ), ((trialEnergy σ R : ℝ) : ℂ) * cexp (-u * R)
      = 2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ))
          * (LSeries (fun n ↦ ((Λ n : ℝ) : ℂ)) (u + 1 / 2) - 1 / (u - 1 / 2)) := by
  have hpt : ∀ R : ℝ, ((trialEnergy σ R : ℝ) : ℂ) * cexp (-u * R)
      = ((∑' n, spike σ n R : ℝ) : ℂ) * cexp (-u * R)
        - ((compensator σ R : ℝ) : ℂ) * cexp (-u * R) := by
    intro R
    unfold compensator
    rw [trialEnergy_eq_tsum_spike, Complex.ofReal_sub, sub_mul]
  simp_rw [hpt]
  rw [integral_sub (integrableOn_tsum_spike hσ hu) (integrableOn_compensator hσ hu)]
  simp_rw [ofReal_tsum_spike_mul]
  rw [laplace_primePart hσ hu, laplace_compensator hσ hu]
  set M : ℂ := 2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ)) with hM
  have hL : ∑' n : ℕ, (((Λ n : ℝ) : ℂ) / ((Real.sqrt n : ℝ) : ℂ))
        * (cexp (-u * Real.log n) * M)
      = LSeries (fun n ↦ ((Λ n : ℝ) : ℂ)) (u + 1 / 2) * M := by
    rw [LSeries, ← tsum_mul_right]
    exact tsum_congr (fun n ↦ primeCoeff_eq_term u M n)
  rw [hL]
  ring

/-- **Laplace transform of the trial energy**, ζ form. For Re u > 1/2,
∫₀^∞ P_σ(R) e^{−uR} dR = M_σ(u) · (−ζ′/ζ(u + 1/2) − 1/(u − 1/2)). -/
theorem laplace_trialEnergy_zeta {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 1 / 2 < u.re) :
    ∫ R in Ioi (0 : ℝ), ((trialEnergy σ R : ℝ) : ℂ) * cexp (-u * R)
      = 2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ))
          * (-deriv riemannZeta (u + 1 / 2) / riemannZeta (u + 1 / 2) - 1 / (u - 1 / 2)) := by
  have hs : 1 < (u + 1 / 2).re := by simp; linarith
  rw [laplace_trialEnergy hσ hu, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.integrableOn_compensator
#print axioms RHFormalization.TrialEnergy.primeCoeff_eq_term
#print axioms RHFormalization.TrialEnergy.laplace_trialEnergy
#print axioms RHFormalization.TrialEnergy.laplace_trialEnergy_zeta
