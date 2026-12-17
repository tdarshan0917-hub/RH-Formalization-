import RHFormalization.TrialEnergy.LandauResidue
import RHFormalization.TrialEnergy.PsiBound

/-!
# Trial energy, piece 5: a one-sided ψ bound implies the Riemann Hypothesis

`riemannHypothesis_of_psi_bound`: if ψ(t) ≤ t + C √t (log t)^k for all t ≥ 1 (some C ≥ 0, k ∈ ℕ),
then Mathlib's `RiemannHypothesis` holds.

Proof, with σ = 1 and E(v) = P_1(v) e^{−v/2}:
* piece 3: the ψ bound gives P_1(v) ≤ 1 + C (v^{k+1}/(k+1)), so E(v) ≤ e^{(β−1)v} eventually for
  every β > 1/2;
* piece 4: `IsPolar E r` with r(ρ) = −M_1(ρ − 1/2) · ord_ρ((s−1)ζ) for ρ ≠ 1/2, and r(x) = 0 for
  real x > 1/2 (no real zeros: piece 1, and nonvanishing on Re s ≥ 1);
* Landau's lemma (vendored from grh-lean) then gives r(ρ) = 0 for Re ρ > β, which is impossible at
  a zero of ζ with 1/2 < Re ρ < 1, since M_1 has no zeros. Choosing β between 1/2 and Re ρ rules
  out every zero with Re ρ > 1/2;
* zeros with Re ρ < 1/2 are reflected by the functional equation (0 < Re ρ) or are trivial
  (Re ρ ≤ 0: completed zeta and the zeros of Γℝ).

No Riemann Hypothesis or GRH theorem is imported: only Landau's lemma and its import closure are
vendored from grh-lean.
-/

open Complex Filter Topology Asymptotics

namespace RHFormalization.TrialEnergy

lemma zetaEntire_ne_zero_of_real {x : ℝ} (hx : 1 / 2 < x) : zetaEntire x ≠ 0 := by
  rcases le_or_gt 1 x with h1 | h1
  · exact entireL_ne_zero (1 : DirichletCharacter ℂ 1) (by simpa using h1)
  · rw [zetaEntire_apply (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)]
    refine mul_ne_zero (fun h ↦ ?_) (riemannZeta_ne_zero_of_mem_Ioo (by linarith) h1)
    have := congrArg Complex.re h
    simp at this
    linarith

lemma landauRes_real_eq_zero {σ x : ℝ} (hx : 1 / 2 < x) : landauRes σ x = 0 := by
  have hne : (x : ℂ) ≠ 1 / 2 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  rw [landauRes, if_neg hne]
  have hord : analyticOrderNatAt zetaEntire x = 0 :=
    (tendsto_sub_mul_logDeriv_entireL (1 : DirichletCharacter ℂ 1) (s := x)).1.mpr
      (zetaEntire_ne_zero_of_real hx)
  rw [hord]
  simp

lemma landauRes_ne_zero_of_zero {σ : ℝ} (hσ : 0 < σ) {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (hρ1 : ρ.re < 1) (hz : riemannZeta ρ = 0) : landauRes σ ρ ≠ 0 := by
  have hne : ρ ≠ 1 / 2 := fun h ↦ by rw [h] at hρ; norm_num at hρ
  have hne1 : ρ ≠ 1 := fun h ↦ by rw [h] at hρ1; simp at hρ1
  rw [landauRes, if_neg hne]
  have hZ : zetaEntire ρ = 0 := by rw [zetaEntire_apply hne1, hz, mul_zero]
  have hord : analyticOrderNatAt zetaEntire ρ ≠ 0 := fun h ↦
    (tendsto_sub_mul_logDeriv_entireL (1 : DirichletCharacter ℂ 1) (s := ρ)).1.mp h hZ
  have h1 : ρ - 1 / 2 ≠ 0 := sub_ne_zero.mpr hne
  have h2 : ρ - 1 / 2 + σ ≠ 0 := fun e ↦ by
    have := congrArg Complex.re e; simp at this; linarith
  have h3 : ρ - 1 / 2 + 2 * σ ≠ 0 := fun e ↦ by
    have := congrArg Complex.re e; simp at this; linarith
  have hσ0 : (σ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hσ.ne'
  unfold windowM
  refine mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ0))
    (mul_ne_zero (mul_ne_zero h1 h2) h3)) ?_
  exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hord)

/-- The ψ bound makes E(v) = P_1(v) e^{−v/2} eventually at most e^{(β−1)v}, for every β > 1/2. -/
lemma landauE_eventually_le {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hψ : ∀ t : ℝ, 1 ≤ t → chebPsi t ≤ t + C * Real.sqrt t * Real.log t ^ k)
    {β : ℝ} (hβ : 1 / 2 < β) :
    ∀ᶠ v in atTop, landauE 1 v ≤ Real.exp ((β - 1) * v) := by
  set b := β - 1 / 2 with hb
  have hb0 : 0 < b := by linarith
  set A := C * (1 + 1) / 2 with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hc : (0 : ℝ) < 1 / (2 * (A + 1)) := by positivity
  have hAc : A * (1 / (2 * (A + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have e1 := (isLittleO_pow_exp_pos_mul_atTop (k + 1) hb0).bound hc
  have e0 := (isLittleO_pow_exp_pos_mul_atTop 0 hb0).bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [e1, e0, eventually_ge_atTop 0] with v hv1 hv0 hvpos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hvpos _),
    abs_of_pos (Real.exp_pos _)] at hv1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_zero, abs_one, abs_of_pos (Real.exp_pos _)] at hv0
  have hP := trialEnergy_le_of_psi (σ := 1) one_pos hC hψ hvpos
  have hdiv : v ^ (k + 1) / ((k : ℝ) + 1) ≤ v ^ (k + 1) :=
    div_le_self (pow_nonneg hvpos _) (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
  have hpoly : 1 + A * (v ^ (k + 1) / ((k : ℝ) + 1)) ≤ Real.exp (b * v) := by
    have h1 : A * (v ^ (k + 1) / ((k : ℝ) + 1)) ≤ A * (1 / (2 * (A + 1)) * Real.exp (b * v)) :=
      mul_le_mul_of_nonneg_left (hdiv.trans hv1) hA0
    have h2 : A * (1 / (2 * (A + 1)) * Real.exp (b * v)) ≤ 1 / 2 * Real.exp (b * v) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hAc (Real.exp_pos _).le
    linarith
  have hexp : Real.exp (b * v) * Real.exp (-(v / 2)) = Real.exp ((β - 1) * v) := by
    rw [← Real.exp_add]
    congr 1
    rw [hb]
    ring
  unfold landauE
  rw [← hexp]
  exact mul_le_mul_of_nonneg_right (hP.trans hpoly) (Real.exp_pos _).le

/-- No zero of ζ with Re ρ > 1/2, given the one-sided ψ bound. -/
lemma riemannZeta_ne_zero_of_psi_bound {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hψ : ∀ t : ℝ, 1 ≤ t → chebPsi t ≤ t + C * Real.sqrt t * Real.log t ^ k)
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
    have hr : ∀ x : ℝ, β < x → 0 ≤ (landauRes 1 x).re := fun x hx ↦ by
      rw [landauRes_real_eq_zero (by linarith)]
      simp
    have hL := (isPolar_landauE (σ := 1) (by norm_num)).landau hβ0 hr
      (landauE_eventually_le hC hψ hβ1) hβρ
    exact landauRes_ne_zero_of_zero one_pos hρ h1 hz hL

/-- Zeros of ζ with Re s ≤ 0 are trivial: via the completed zeta Λ(s) = Λ(1 − s), nonvanishing on
Re ≥ 1, and the zeros of Γℝ. -/
lemma riemannZeta_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) : riemannZeta s ≠ 0 := by
  by_cases h0 : s = 0
  · rw [h0, riemannZeta_zero]; norm_num
  have h10 : 1 - s ≠ 0 := fun e ↦ by
    have := congrArg Complex.re e; simp at this; linarith
  have h1s : 1 - s ≠ 1 := fun e ↦ h0 (by linear_combination -e)
  have hre : 1 ≤ (1 - s).re := by simp; linarith
  have hz1 : riemannZeta (1 - s) ≠ 0 := by
    intro hz
    apply entireL_ne_zero (1 : DirichletCharacter ℂ 1) hre
    show zetaEntire (1 - s) = 0
    rw [zetaEntire_apply h1s, hz, mul_zero]
  have hΛ1 : completedRiemannZeta (1 - s) ≠ 0 := by
    intro hΛ
    apply hz1
    rw [riemannZeta_def_of_ne_zero h10, hΛ, zero_div]
  have hΛ : completedRiemannZeta s ≠ 0 := by
    rw [← completedRiemannZeta_one_sub]
    exact hΛ1
  have hG : Gammaℝ s ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, rfl⟩
    rcases n with _ | n
    · simp at h0
    · exact htriv ⟨n, by push_cast; ring⟩
  rw [riemannZeta_def_of_ne_zero h0]
  exact div_ne_zero hΛ hG

/-- **Engine slot.** A one-sided bound ψ(t) ≤ t + C √t (log t)^k for all t ≥ 1 implies the
Riemann Hypothesis (Mathlib's `RiemannHypothesis`). -/
theorem riemannHypothesis_of_psi_bound {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hψ : ∀ t : ℝ, 1 ≤ t → chebPsi t ≤ t + C * Real.sqrt t * Real.log t ^ k) :
    RiemannHypothesis := by
  intro s hs htriv hs1
  rcases lt_trichotomy s.re (1 / 2) with h | h | h
  · exfalso
    rcases le_or_gt s.re 0 with h0 | h0
    · exact riemannZeta_ne_zero_of_re_nonpos h0 htriv hs
    · have hn : ∀ n : ℕ, s ≠ -n := fun n e ↦ by
        have := congrArg Complex.re e
        simp at this
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h1s : riemannZeta (1 - s) = 0 := by
        rw [riemannZeta_one_sub hn hs1, hs, mul_zero]
      refine riemannZeta_ne_zero_of_psi_bound hC hψ (ρ := 1 - s) (by simp; linarith)
        (fun e ↦ ?_) h1s
      have := congrArg Complex.re e
      simp at this
      linarith
  · exact h
  · exact absurd hs (riemannZeta_ne_zero_of_psi_bound hC hψ h hs1)

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.landauE_eventually_le
#print axioms RHFormalization.TrialEnergy.riemannZeta_ne_zero_of_psi_bound
#print axioms RHFormalization.TrialEnergy.riemannHypothesis_of_psi_bound
