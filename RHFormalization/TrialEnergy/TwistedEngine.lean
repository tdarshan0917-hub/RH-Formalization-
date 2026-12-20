import RHFormalization.TrialEnergy.TwistedLandau
import RHFormalization.TrialEnergy.Engine
import RHFormalization.Vendor.GRH.Lib.Analytic.QuadraticTwist.ZeroFreeTwist

/-!
# Twisted trial energy, piece T4: per-d non-split bounds imply RH

For a prime d ≡ 7 mod 8 let χ_d = `quadTwist 1 d`, the Legendre symbol (·/d) seen as a character
mod 8d, and c_d(n) = 1 − χ_d(n) the non-split weight.

`riemannHypothesis_of_twisted_subexp`: if for every prime d ≡ 7 mod 8 the filtered energy
P_{σ,c_d}(R) grows subexponentially from above, then RH.

Proof of "no zero with Re ρ > 1/2": given such a zero ρ, grh-lean's zero-density lemma
`exists_entireL_quadTwist_ne_zero` (vendored) picks d ≡ 7 mod 8 with L(ρ, χ_d) ≠ 0. Landau's lemma
for the filtered energy (T2) forces its residue M_σ(ρ − 1/2)(ord_ρ L_d − ord_ρ Z) to vanish, i.e.
ord_ρ Z = ord_ρ L_d = 0, contradicting ζ(ρ) = 0. Zeros with Re ρ < 1/2 are handled as in piece 5.
-/

open Complex Filter Topology MeasureTheory

namespace RHFormalization.TrialEnergy

/-- A Dirichlet character with χ² = 1 is real-valued. -/
lemma im_eq_zero_of_sq_eq_one {M : ℕ} {χ : DirichletCharacter ℂ M} (h : χ ^ 2 = 1) (n : ℕ) :
    (χ n).im = 0 := by
  by_cases hu : IsUnit (n : ZMod M)
  · have hsq : χ (n : ZMod M) * χ (n : ZMod M) = 1 := by
      rw [← sq, ← MulChar.pow_apply' χ two_ne_zero, h, MulChar.one_apply hu]
    rcases mul_self_eq_one_iff.mp hsq with h1 | h1 <;> rw [h1] <;> simp
  · rw [MulChar.map_nonunit χ hu]
    simp

lemma chiK_isQuadratic (d : ℕ) [Fact d.Prime] : (chiK d).IsQuadratic := by
  unfold chiK
  convert quadraticChar_isQuadratic (ZMod d)

lemma chiK_ne_one (d : ℕ) [Fact d.Prime] (hd : d ≠ 2) : chiK d ≠ 1 := by
  unfold chiK
  convert quadraticChar_ne_one (F := ZMod d) (by rw [ZMod.ringChar_zmod_n]; exact hd)

lemma quadTwist_sq (d : ℕ) [Fact d.Prime] :
    (quadTwist (1 : DirichletCharacter ℂ 8) d) ^ 2 = 1 := by
  unfold quadTwist
  rw [map_one, one_mul, ← map_pow, MulChar.ringHomComp_pow, (chiK_isQuadratic d).sq_eq_one,
    MulChar.ringHomComp_one, map_one]

lemma quadTwist_ne_one (d : ℕ) [Fact d.Prime] (hd : d ≠ 2) :
    quadTwist (1 : DirichletCharacter ℂ 8) d ≠ 1 := by
  intro h
  unfold quadTwist at h
  rw [map_one, one_mul] at h
  have h2 : (chiK d).ringHomComp (algebraMap ℤ ℂ) = 1 :=
    DirichletCharacter.changeLevel_injective (by simp) (h.trans (map_one _).symm)
  have h3 : chiK d = 1 := by
    ext a
    have := congrArg (fun ψ : DirichletCharacter ℂ d ↦ ψ (a : ZMod d)) h2
    simp only [MulChar.ringHomComp_apply, MulChar.one_apply_coe, eq_intCast] at this
    rw [MulChar.one_apply_coe]
    exact_mod_cast this
  exact chiK_ne_one d hd h3

/-- No zero of ζ with Re ρ > 1/2, given the per-d non-split bounds. -/
lemma riemannZeta_ne_zero_of_twisted {σ : ℝ} (hσ : 0 < σ)
    (h : ∀ d : Nat.Primes, (d : ZMod 8) = 7 → ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop,
      twistedEnergy σ (twistWeight (quadTwist (1 : DirichletCharacter ℂ 8) d)) R
        ≤ Real.exp (ε * R))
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
  have hr : ∀ x : ℝ, β < x → 0 ≤ (twistRes σ χ x).re := by
    intro x hx
    have hz' : zetaEntire ((x : ℂ) + 1 / 2) ≠ 0 := by
      have := zetaEntire_ne_zero_of_real (x := x + 1 / 2) (by linarith)
      push_cast at this
      exact this
    have hordZ : analyticOrderNatAt zetaEntire ((x : ℂ) + 1 / 2) = 0 :=
      (tendsto_sub_mul_logDeriv_entireL (1 : DirichletCharacter ℂ 1)
        (s := (x : ℂ) + 1 / 2)).1.mpr hz'
    have hW : windowM σ (x : ℂ)
        = ((2 * σ ^ 2 / (x * (x + σ) * (x + 2 * σ)) : ℝ) : ℂ) := by
      unfold windowM
      norm_cast
    have hr0 : 0 ≤ 2 * σ ^ 2 / (x * (x + σ) * (x + 2 * σ)) := by
      have : 0 < x := by linarith
      positivity
    rw [twistRes, hordZ, hW]
    simp only [Nat.cast_zero, neg_zero, zero_add, Complex.re_ofReal_mul, Complex.natCast_re]
    exact mul_nonneg hr0 (Nat.cast_nonneg _)
  have hw : ∀ᶠ v in atTop, twistE σ (twistWeight χ) v ≤ Real.exp ((β - 1) * v) := by
    filter_upwards [h d e β hβ0] with v hv
    unfold twistE
    calc twistedEnergy σ (twistWeight χ) v * Real.exp (-v)
        ≤ Real.exp (β * v) * Real.exp (-v) :=
          mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le
      _ = Real.exp ((β - 1) * v) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hL0 := (isPolar_twisted hσ hχ hreal).landau hβ0 hr hw hβρ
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

/-- **Twisted endpoint.** If, for some σ > 0 and every prime d ≡ 7 mod 8, the non-split filtered
trial energy P_{σ, 1 − χ_d} grows subexponentially from above, then the Riemann Hypothesis holds. -/
theorem riemannHypothesis_of_twisted_subexp {σ : ℝ} (hσ : 0 < σ)
    (h : ∀ d : Nat.Primes, (d : ZMod 8) = 7 → ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop,
      twistedEnergy σ (twistWeight (quadTwist (1 : DirichletCharacter ℂ 8) d)) R
        ≤ Real.exp (ε * R)) :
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
      refine riemannZeta_ne_zero_of_twisted hσ h (ρ := 1 - s) (by simp; linarith)
        (fun e ↦ ?_) h1s
      have := congrArg Complex.re e
      simp at this
      linarith
  · exact heq
  · exact absurd hs (riemannZeta_ne_zero_of_twisted hσ h hgt hs1)

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.quadTwist_sq
#print axioms RHFormalization.TrialEnergy.quadTwist_ne_one
#print axioms RHFormalization.TrialEnergy.riemannZeta_ne_zero_of_twisted
#print axioms RHFormalization.TrialEnergy.riemannHypothesis_of_twisted_subexp
