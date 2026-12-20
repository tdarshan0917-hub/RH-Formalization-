import RHFormalization.TrialEnergy.TwistedEngine
import RHFormalization.TrialEnergy.EngineLower

/-!
# Twisted trial energy, piece T5: per-d lower bounds also imply RH

The twist chosen by `exists_entireL_quadTwist_ne_zero` has L(s, χ_d) ≠ 0 on Re s ≥ β′,
|Im s| ≤ |Im ρ|, which contains every real point used by Landau's lemma. So for that twist both
real-axis orders vanish, the real residues are 0, and Landau applies to −E as well
(`IsPolar.neg'`). Result: lower bounds −e^{εR} ≤ P_{σ, 1−χ_d}(R) for every prime d ≡ 7 mod 8
also imply RH. (Observation due to GPT in the research relay.)
-/

open Complex Filter Topology MeasureTheory

namespace RHFormalization.TrialEnergy

/-- No zero of ζ with Re ρ > 1/2, given per-d non-split lower bounds. -/
lemma riemannZeta_ne_zero_of_twisted_lower {σ : ℝ} (hσ : 0 < σ)
    (h : ∀ d : Nat.Primes, (d : ZMod 8) = 7 → ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop,
      -Real.exp (ε * R)
        ≤ twistedEnergy σ (twistWeight (quadTwist (1 : DirichletCharacter ℂ 8) d)) R)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) (hρ1 : ρ ≠ 1) : riemannZeta ρ ≠ 0 := by
  intro hz
  -- choose the twist
  set β' := (1 / 2 + ρ.re) / 2 with hβ'
  have hβ'1 : 1 / 2 < β' := by linarith
  have hβ'ρ : β' ≤ ρ.re := by linarith
  have ha : IsUnit (7 : ZMod 8) := by
    simpa using (ZMod.isUnit_iff_coprime 7 8).mpr (by norm_num)
  have H : ∀ d : Nat.Primes, (d : ZMod 8) = 7 → (d : ℕ) % 8 = 7 ∧ Nat.Coprime 8 d := by
    intro d e
    have h7 : (d : ℕ) % 8 = 7 := by
      have e' : (((d : ℕ)) : ZMod 8) = ((7 : ℕ) : ZMod 8) := by exact_mod_cast e
      simpa using (ZMod.natCast_eq_natCast_iff' _ _ _).mp e'
    refine ⟨h7, ?_⟩
    unfold Nat.Coprime
    rw [Nat.gcd_rec, h7]
    all_goals norm_num
  obtain ⟨d, e, hL⟩ := exists_entireL_quadTwist_ne_zero (N := 8) |ρ.im| hβ'1 ha H
  have hd2 : (d : ℕ) ≠ 2 := by
    intro h2
    have := (H d e).1
    rw [h2] at this
    norm_num at this
  set χ := quadTwist (1 : DirichletCharacter ℂ 8) (d : ℕ) with hχdef
  have hLρ : entireL χ ρ ≠ 0 := hL 1 ρ hβ'ρ le_rfl
  have hχ : χ ≠ 1 := quadTwist_ne_one (d : ℕ) hd2
  have hreal : ∀ n : ℕ, (χ n).im = 0 := im_eq_zero_of_sq_eq_one (quadTwist_sq (d : ℕ))
  -- Landau for the filtered energy
  set β := (ρ.re - 1 / 2) / 2 with hβ
  have hβ0 : 0 < β := by linarith
  have hβρ : β < (ρ - 1 / 2).re := by simp; linarith
  have hr : ∀ x : ℝ, β < x → 0 ≤ ((-twistRes σ χ) x).re := by
    intro x hx
    have hz' : zetaEntire ((x : ℂ) + 1 / 2) ≠ 0 := by
      have := zetaEntire_ne_zero_of_real (x := x + 1 / 2) (by linarith)
      push_cast at this
      exact this
    have hordZ : analyticOrderNatAt zetaEntire ((x : ℂ) + 1 / 2) = 0 :=
      (tendsto_sub_mul_logDeriv_entireL (1 : DirichletCharacter ℂ 1)
        (s := (x : ℂ) + 1 / 2)).1.mpr hz'
    -- the selected twist has no zero at the real point x + 1/2 either
    have hLx : entireL χ ((x : ℂ) + 1 / 2) ≠ 0 :=
      hL 1 ((x : ℂ) + 1 / 2) (by simp; linarith) (by simp)
    have hordL : analyticOrderNatAt (entireL χ) ((x : ℂ) + 1 / 2) = 0 :=
      (tendsto_sub_mul_logDeriv_entireL χ (s := (x : ℂ) + 1 / 2)).1.mpr hLx
    show 0 ≤ (-(twistRes σ χ x)).re
    rw [twistRes, hordZ, hordL]
    simp
  have hw : ∀ᶠ v in atTop, (-twistE σ (twistWeight χ)) v ≤ Real.exp ((β - 1) * v) := by
    filter_upwards [h d e β hβ0] with v hv
    show -(twistedEnergy σ (twistWeight χ) v * Real.exp (-v)) ≤ _
    calc -(twistedEnergy σ (twistWeight χ) v * Real.exp (-v))
        = (-twistedEnergy σ (twistWeight χ) v) * Real.exp (-v) := by ring
      _ ≤ Real.exp (β * v) * Real.exp (-v) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp ((β - 1) * v) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hL0' := (IsPolar.neg' (isPolar_twisted hσ hχ hreal)).landau hβ0 hr hw hβρ
  have hL0 : twistRes σ χ (ρ - 1 / 2) = 0 := by
    have : -(twistRes σ χ (ρ - 1 / 2)) = 0 := hL0'
    exact neg_eq_zero.mp this
  -- the residue at ρ − 1/2 cannot vanish
  have hZ : zetaEntire ρ = 0 := by rw [zetaEntire_apply hρ1, hz, mul_zero]
  have hordZ : analyticOrderNatAt zetaEntire ρ ≠ 0 := fun h0 ↦
    (tendsto_sub_mul_logDeriv_entireL (1 : DirichletCharacter ℂ 1) (s := ρ)).1.mp h0 hZ
  have hordL : analyticOrderNatAt (entireL χ) ρ = 0 :=
    (tendsto_sub_mul_logDeriv_entireL χ (s := ρ)).1.mpr hLρ
  have hW0 : windowM σ (ρ - 1 / 2) ≠ 0 := by
    unfold windowM
    have hσ0 : (σ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hσ.ne'
    exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ0))
      (windowM_den_ne_zero' hσ (by simp; linarith))
  rw [twistRes, sub_add_cancel, hordL] at hL0
  simp only [Nat.cast_zero, add_zero] at hL0
  rcases mul_eq_zero.mp hL0 with h1 | h1
  · exact hW0 h1
  · exact hordZ (by exact_mod_cast neg_eq_zero.mp h1)

/-- **Twisted lower-bound endpoint.** If, for some σ > 0 and every prime d ≡ 7 mod 8, the non-split filtered
trial energy P_{σ, 1 − χ_d} is bounded below by −e^{εR} eventually (every ε > 0), then the Riemann Hypothesis holds. -/
theorem riemannHypothesis_of_twisted_lower {σ : ℝ} (hσ : 0 < σ)
    (h : ∀ d : Nat.Primes, (d : ZMod 8) = 7 → ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop,
      -Real.exp (ε * R)
        ≤ twistedEnergy σ (twistWeight (quadTwist (1 : DirichletCharacter ℂ 8) d)) R) :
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
      refine riemannZeta_ne_zero_of_twisted_lower hσ h (ρ := 1 - s) (by simp; linarith)
        (fun e ↦ ?_) h1s
      have := congrArg Complex.re e
      simp at this
      linarith
  · exact heq
  · exact absurd hs (riemannZeta_ne_zero_of_twisted_lower hσ h hgt hs1)

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.riemannZeta_ne_zero_of_twisted_lower
#print axioms RHFormalization.TrialEnergy.riemannHypothesis_of_twisted_lower
