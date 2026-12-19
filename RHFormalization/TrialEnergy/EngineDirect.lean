import RHFormalization.TrialEnergy.Engine

/-!
# Trial energy, piece 5b: the direct endpoint — growth of P_σ itself implies RH

Piece 5 assumed a one-sided ψ bound, but only used it to bound P_σ. This file exposes the
endpoint directly, so that any estimate on the trial energy (two-scale, finite-field / CM,
operator-energy) can enter without passing through ψ:

* `riemannHypothesis_of_trialEnergy_subexp`: if for some σ ≥ 1/2 and every ε > 0,
  P_σ(R) ≤ e^{εR} for all large R, then RH;
* `riemannHypothesis_of_trialEnergy_poly`: the special case P_σ(R) ≤ A (1 + R)^k for R ≥ 0.
-/

open Complex Filter Topology Asymptotics

namespace RHFormalization.TrialEnergy

lemma landauE_eventually_le_of_subexp {σ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, trialEnergy σ R ≤ Real.exp (ε * R))
    {β : ℝ} (hβ : 1 / 2 < β) :
    ∀ᶠ v in atTop, landauE σ v ≤ Real.exp ((β - 1) * v) := by
  filter_upwards [h (β - 1 / 2) (by linarith)] with v hv
  unfold landauE
  calc trialEnergy σ v * Real.exp (-(v / 2))
      ≤ Real.exp ((β - 1 / 2) * v) * Real.exp (-(v / 2)) :=
        mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le
    _ = Real.exp ((β - 1) * v) := by
        rw [← Real.exp_add]
        congr 1
        ring

lemma riemannZeta_ne_zero_of_subexp {σ : ℝ} (hσ : 1 / 2 ≤ σ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, trialEnergy σ R ≤ Real.exp (ε * R))
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) (hρ1 : ρ ≠ 1) : riemannZeta ρ ≠ 0 := by
  intro hz
  rcases le_or_gt 1 ρ.re with h1 | h1
  · apply entireL_ne_zero (1 : DirichletCharacter ℂ 1) h1
    show zetaEntire ρ = 0
    rw [zetaEntire_apply hρ1, hz, mul_zero]
  · set β := (1 / 2 + ρ.re) / 2 with hβ
    have hβ0 : 0 < β := by linarith
    have hβ1 : 1 / 2 < β := by linarith
    have hβρ : β < ρ.re := by linarith
    have hr : ∀ x : ℝ, β < x → 0 ≤ (landauRes σ x).re := fun x hx ↦ by
      rw [landauRes_real_eq_zero (by linarith)]
      simp
    have hL := (isPolar_landauE hσ).landau hβ0 hr (landauE_eventually_le_of_subexp h hβ1) hβρ
    exact landauRes_ne_zero_of_zero (by linarith) hρ h1 hz hL

/-- **Direct endpoint.** If for some σ ≥ 1/2 the trial energy grows subexponentially from above
(for every ε > 0, P_σ(R) ≤ e^{εR} eventually), then the Riemann Hypothesis holds. -/
theorem riemannHypothesis_of_trialEnergy_subexp {σ : ℝ} (hσ : 1 / 2 ≤ σ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, trialEnergy σ R ≤ Real.exp (ε * R)) :
    RiemannHypothesis := by
  intro s hs htriv hs1
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    rcases le_or_gt s.re 0 with h0 | h0
    · exact riemannZeta_ne_zero_of_re_nonpos h0 htriv hs
    · have hn : ∀ n : ℕ, s ≠ -n := fun n e ↦ by
        have := congrArg Complex.re e
        simp at this
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h1s : riemannZeta (1 - s) = 0 := by
        rw [riemannZeta_one_sub hn hs1, hs, mul_zero]
      refine riemannZeta_ne_zero_of_subexp hσ h (ρ := 1 - s) (by simp; linarith)
        (fun e ↦ ?_) h1s
      have := congrArg Complex.re e
      simp at this
      linarith
  · exact heq
  · exact absurd hs (riemannZeta_ne_zero_of_subexp hσ h hgt hs1)

/-- **Direct endpoint, polynomial form.** If P_σ(R) ≤ A (1 + R)^k for all R ≥ 0, for some
σ ≥ 1/2, then the Riemann Hypothesis holds. -/
theorem riemannHypothesis_of_trialEnergy_poly {σ A : ℝ} {k : ℕ} (hσ : 1 / 2 ≤ σ)
    (hP : ∀ R : ℝ, 0 ≤ R → trialEnergy σ R ≤ A * (1 + R) ^ k) : RiemannHypothesis := by
  refine riemannHypothesis_of_trialEnergy_subexp hσ (fun ε hε ↦ ?_)
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have ht : (0 : ℝ) < 2 ^ k * (|A| + 1) := by positivity
  have e := (isLittleO_pow_exp_pos_mul_atTop k hε).bound
    (by positivity : (0 : ℝ) < 1 / (2 ^ k * (|A| + 1)))
  filter_upwards [e, eventually_ge_atTop 1] with R hR hR1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) _),
    abs_of_pos (Real.exp_pos _)] at hR
  have h1 : (1 + R) ^ k ≤ 2 ^ k * R ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) k
  have hE := Real.exp_pos (ε * R)
  have hfrac : |A| * 2 ^ k / (2 ^ k * (|A| + 1)) ≤ 1 := by
    rw [div_le_one ht]
    nlinarith [abs_nonneg A]
  calc trialEnergy σ R ≤ A * (1 + R) ^ k := hP R (by linarith)
    _ ≤ |A| * (1 + R) ^ k :=
        mul_le_mul_of_nonneg_right (le_abs_self A) (pow_nonneg (by linarith) _)
    _ ≤ |A| * (2 ^ k * R ^ k) := mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
    _ ≤ |A| * (2 ^ k * (1 / (2 ^ k * (|A| + 1)) * Real.exp (ε * R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR h2.le) (abs_nonneg A)
    _ = |A| * 2 ^ k / (2 ^ k * (|A| + 1)) * Real.exp (ε * R) := by ring
    _ ≤ Real.exp (ε * R) := mul_le_of_le_one_left hE.le hfrac

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.riemannHypothesis_of_trialEnergy_subexp
#print axioms RHFormalization.TrialEnergy.riemannHypothesis_of_trialEnergy_poly
