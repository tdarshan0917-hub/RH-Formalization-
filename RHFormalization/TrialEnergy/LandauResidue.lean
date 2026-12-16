import RHFormalization.TrialEnergy.LandauAnalytic
import RHFormalization.TrialEnergy.ZetaNegReal

/-!
# Trial energy, piece 4b-4: residues of Φ, and `IsPolar` for E

For σ ≥ 1/2 the window multiplier M_σ(s − 1/2) has exactly one pole with Re s > 0, at s = 1/2.
So for Re ρ > 0, (z − ρ)Φ(z) has a limit as z → ρ (z ≠ ρ):

* ρ ≠ 1/2: the limit is −M_σ(ρ − 1/2) · ord_ρ(Z) (grh-lean's `tendsto_sub_mul_logDeriv_entireL`);
* ρ = 1/2: Z(1/2) = −ζ(1/2)/2 ≠ 0 (piece 1), so Z′/Z is analytic there and the limit is
  G(1/2) · (−Z′/Z(1/2)) with G(z) = (z − 1/2) M_σ(z − 1/2) = 2σ² / ((z − 1/2 + σ)(z − 1/2 + 2σ)).

With 4b-1 to 4b-3 this gives `IsPolar (landauE σ) (landauRes σ)`, the hypothesis of Landau's lemma.
-/

open Complex Filter Topology Set MeasureTheory

namespace RHFormalization.TrialEnergy

/-- Z(s) = (s − 1)ζ(s) for s ≠ 1. -/
lemma zetaEntire_apply {s : ℂ} (hs : s ≠ 1) : zetaEntire s = (s - 1) * riemannZeta s := by
  have h1 : zetaEntire = DirichletCharacter.LFunctionTrivChar₁ 1 := by
    show entireL (1 : DirichletCharacter ℂ 1) = _
    unfold entireL
    rw [if_pos rfl]
  rw [h1, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
  simp only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]

lemma zetaEntire_half_ne_zero : zetaEntire (1 / 2) ≠ 0 := by
  rw [zetaEntire_apply (by norm_num)]
  have hz : riemannZeta ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_mem_Ioo (by norm_num) (by norm_num)
  have hc : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  rw [hc] at hz
  exact mul_ne_zero (by norm_num) hz

/-- G(z) = 2σ² / ((z − 1/2 + σ)(z − 1/2 + 2σ)) = (z − 1/2) M_σ(z − 1/2) away from z = 1/2. -/
noncomputable def windowG (σ : ℝ) (z : ℂ) : ℂ :=
  2 * (σ : ℂ) ^ 2 / ((z - 1 / 2 + σ) * (z - 1 / 2 + 2 * σ))

lemma sub_half_mul_windowM (σ : ℝ) {z : ℂ} (hz : z - 1 / 2 ≠ 0) :
    (z - 1 / 2) * windowM σ (z - 1 / 2) = windowG σ z := by
  unfold windowM windowG
  rw [mul_div_assoc', mul_assoc (z - 1 / 2) (z - 1 / 2 + σ), mul_div_mul_left _ _ hz]

/-- The residue data: r(ρ) = lim_{z → ρ} (z − ρ)Φ(z). -/
noncomputable def landauRes (σ : ℝ) (ρ : ℂ) : ℂ :=
  if ρ = 1 / 2 then windowG σ (1 / 2) * (-logDeriv zetaEntire (1 / 2))
  else windowM σ (ρ - 1 / 2) * (-((analyticOrderNatAt zetaEntire ρ : ℕ) : ℂ))

lemma analyticAt_logDeriv_zetaEntire {s : ℂ} (hs : zetaEntire s ≠ 0) :
    AnalyticAt ℂ (logDeriv zetaEntire) s := by
  have hA : AnalyticAt ℂ zetaEntire s := analyticAt_entireL 1 s
  have e : logDeriv zetaEntire = fun z ↦ deriv zetaEntire z / zetaEntire z := rfl
  rw [e]
  exact hA.deriv.div hA hs

lemma tendsto_landauRes {σ : ℝ} (hσ : 1 / 2 ≤ σ) {ρ : ℂ} (hρ : 0 < ρ.re) :
    Tendsto (fun z ↦ (z - ρ) * landauPhi σ z) (𝓝[≠] ρ) (𝓝 (landauRes σ ρ)) := by
  have hσ0 : (σ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  by_cases h : ρ = 1 / 2
  · subst h
    rw [landauRes, if_pos rfl]
    have hden : ((1 / 2 : ℂ) - 1 / 2 + σ) * ((1 / 2 : ℂ) - 1 / 2 + 2 * σ) ≠ 0 := by
      rw [show (1 / 2 : ℂ) - 1 / 2 + σ = σ by ring,
        show (1 / 2 : ℂ) - 1 / 2 + 2 * σ = 2 * σ by ring]
      exact mul_ne_zero hσ0 (mul_ne_zero two_ne_zero hσ0)
    have hG : AnalyticAt ℂ (windowG σ) (1 / 2) := by
      unfold windowG
      exact analyticAt_const.div (by fun_prop) hden
    have hL := analyticAt_logDeriv_zetaEntire zetaEntire_half_ne_zero
    have hlim : Tendsto (fun z ↦ windowG σ z * -logDeriv zetaEntire z) (𝓝[≠] (1 / 2))
        (𝓝 (windowG σ (1 / 2) * -logDeriv zetaEntire (1 / 2))) :=
      ((hG.continuousAt.tendsto.mul hL.continuousAt.tendsto.neg)).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z - 1 / 2 ≠ 0 := sub_ne_zero.mpr hz
    unfold landauPhi
    rw [← mul_assoc, sub_half_mul_windowM σ hz']
  · rw [landauRes, if_neg h]
    have h1 : ρ - 1 / 2 ≠ 0 := sub_ne_zero.mpr h
    have h2 : ρ - 1 / 2 + σ ≠ 0 := fun e ↦ by
      have := congrArg Complex.re e; simp at this; linarith
    have h3 : ρ - 1 / 2 + 2 * σ ≠ 0 := fun e ↦ by
      have := congrArg Complex.re e; simp at this; linarith
    have hW : AnalyticAt ℂ (fun z : ℂ ↦ windowM σ (z - 1 / 2)) ρ := by
      unfold windowM
      exact analyticAt_const.div (by fun_prop) (mul_ne_zero (mul_ne_zero h1 h2) h3)
    have hres := (tendsto_sub_mul_logDeriv_entireL (1 : DirichletCharacter ℂ 1) (s := ρ)).2
    simp only [add_zero] at hres
    have hlim := (hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hres.neg
    refine hlim.congr (fun z ↦ ?_)
    unfold landauPhi
    ring

/-- **Landau's hypothesis holds for the trial energy** (σ ≥ 1/2). -/
theorem isPolar_landauE {σ : ℝ} (hσ : 1 / 2 ≤ σ) : IsPolar (landauE σ) (landauRes σ) := by
  have hσ0 : 0 < σ := by linarith
  exact ⟨measurable_landauE hσ0, 4, landauPhi σ, meromorphic_landauPhi σ,
    fun v hv ↦ abs_landauE_le hσ0 hv,
    fun s hs ↦ landauPhi_eq_integral hσ0 (by linarith),
    analyticOnNhd_sub_one_mul_landauPhi hσ0,
    fun ρ hρ ↦ tendsto_landauRes hσ hρ⟩

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.zetaEntire_half_ne_zero
#print axioms RHFormalization.TrialEnergy.tendsto_landauRes
#print axioms RHFormalization.TrialEnergy.isPolar_landauE
