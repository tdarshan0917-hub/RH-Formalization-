import RHFormalization.TrialEnergy.EngineDirect

/-!
# Trial energy, piece 5c: lower bounds on P_σ also imply RH

Landau's lemma needs a one-sided bound and nonnegative real residues on the real axis. For the
untwisted trial energy the real residues vanish (`landauRes_real_eq_zero`: ζ has no real zeros
right of 1/2), so the lemma applies equally to −E. Hence a lower bound

  P_σ(R) ≥ −e^{εR} eventually, for every ε > 0 (some σ ≥ 1/2),

also implies RH. This is the direction produced by size-versus-divisibility (Chebyshev,
Gelfond–Schnirelman type) arguments, which bound prime sums from below.

(For the twisted energy this reversal is not available: there a real zero of L(s, χ_d) would give a
positive real residue, and negating it breaks Landau's sign condition.)
-/

open Complex Filter Topology Asymptotics MeasureTheory Set

namespace RHFormalization.TrialEnergy

/-- `IsPolar` is preserved by negation, with negated residues. -/
lemma IsPolar.neg' {E : ℝ → ℝ} {r : ℂ → ℂ} (h : IsPolar E r) : IsPolar (-E) (-r) := by
  obtain ⟨hm, C, Φ, hM, hb, ht, ha, hr⟩ := h
  refine ⟨hm.neg, C, fun s ↦ -Φ s, fun x ↦ (hM x).neg, fun v hv ↦ ?_, fun s hs ↦ ?_,
    fun s hs ↦ ?_, fun ρ hρ ↦ ?_⟩
  · simpa using hb v hv
  · show -Φ s = _
    rw [ht s hs, ← MeasureTheory.integral_neg]
    congr 1
    funext v
    simp only [Pi.neg_apply, Complex.ofReal_neg, neg_mul]
  · exact ((ha s hs).neg).congr (Filter.Eventually.of_forall fun z ↦ by
      show -((z - 1) * Φ z) = (z - 1) * -Φ z
      ring)
  · exact (hr ρ hρ).neg.congr (fun z ↦ by ring)

lemma riemannZeta_ne_zero_of_lower {σ : ℝ} (hσ : 1 / 2 ≤ σ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, -Real.exp (ε * R) ≤ trialEnergy σ R)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) (hρ1 : ρ ≠ 1) : riemannZeta ρ ≠ 0 := by
  intro hz
  rcases le_or_gt 1 ρ.re with h1 | h1
  · apply entireL_ne_zero (1 : DirichletCharacter ℂ 1) h1
    show zetaEntire ρ = 0
    rw [zetaEntire_apply hρ1, hz, mul_zero]
  · set β := (1 / 2 + ρ.re) / 2 with hβ
    have hβ0 : 0 < β := by linarith
    have hβρ : β < ρ.re := by linarith
    have hr : ∀ x : ℝ, β < x → 0 ≤ ((-landauRes σ) x).re := fun x hx ↦ by
      show 0 ≤ (-(landauRes σ x)).re
      rw [landauRes_real_eq_zero (by linarith)]
      simp
    have hw : ∀ᶠ v in atTop, (-landauE σ) v ≤ Real.exp ((β - 1) * v) := by
      filter_upwards [h (β - 1 / 2) (by linarith)] with v hv
      show -(trialEnergy σ v * Real.exp (-(v / 2))) ≤ _
      calc -(trialEnergy σ v * Real.exp (-(v / 2)))
          = (-trialEnergy σ v) * Real.exp (-(v / 2)) := by ring
        _ ≤ Real.exp ((β - 1 / 2) * v) * Real.exp (-(v / 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = Real.exp ((β - 1) * v) := by
            rw [← Real.exp_add]
            congr 1
            ring
    have hL := (IsPolar.neg' (isPolar_landauE hσ)).landau hβ0 hr hw hβρ
    have hL' : landauRes σ ρ = 0 := by
      have : -(landauRes σ ρ) = 0 := hL
      exact neg_eq_zero.mp this
    exact landauRes_ne_zero_of_zero (by linarith) hρ h1 hz hL'

/-- **Lower-bound endpoint.** If for some σ ≥ 1/2 and every ε > 0, P_σ(R) ≥ −e^{εR} for all large
R, then the Riemann Hypothesis holds. -/
theorem riemannHypothesis_of_trialEnergy_lower {σ : ℝ} (hσ : 1 / 2 ≤ σ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, -Real.exp (ε * R) ≤ trialEnergy σ R) :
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
      refine riemannZeta_ne_zero_of_lower hσ h (ρ := 1 - s) (by simp; linarith)
        (fun e ↦ ?_) h1s
      have := congrArg Complex.re e
      simp at this
      linarith
  · exact heq
  · exact absurd hs (riemannZeta_ne_zero_of_lower hσ h hgt hs1)

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.IsPolar.neg'
#print axioms RHFormalization.TrialEnergy.riemannHypothesis_of_trialEnergy_lower
