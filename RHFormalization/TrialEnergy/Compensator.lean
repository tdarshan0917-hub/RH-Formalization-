import RHFormalization.TrialEnergy.TrialKernel

/-!
# Trial energy, piece 2b: the compensator

The smooth part of P_σ(R) is the compensator
  C_σ(R) = ∫₀^R e^{x/2} (1 − e^{−σ(R−x)})² dx.
Closed form (checked symbolically):
  C_σ(R) = A₁ e^{R/2} − 2 + A₂ e^{−σR} + A₃ e^{−2σR},
  A₁ = 2 − 2/(σ+½) + 1/(2σ+½),  A₂ = 2/(σ+½),  A₃ = −1/(2σ+½),
and its Laplace transform, for Re u > ½, is
  ∫₀^∞ C_σ(R) e^{−uR} dR = 2σ² / (u (u+σ) (u+2σ)) · 1/(u − ½).
-/

open MeasureTheory Set Complex intervalIntegral

namespace RHFormalization.TrialEnergy

/-- The compensator C_σ(R) = ∫₀^R e^{x/2} k_σ(R − x) dx. -/
noncomputable def compensator (σ R : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..R, Real.exp (x / 2) * trialKernel σ (R - x)

private lemma add_half_ne_zero {σ : ℝ} (hσ : 0 < σ) : (σ : ℂ) + 1 / 2 ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith

private lemma two_mul_add_half_ne_zero {σ : ℝ} (hσ : 0 < σ) : 2 * (σ : ℂ) + 1 / 2 ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith

/-- **Closed form of the compensator.** -/
lemma compensator_eq {σ : ℝ} (hσ : 0 < σ) (R : ℝ) :
    ((compensator σ R : ℝ) : ℂ)
      = (2 - 2 / ((σ : ℂ) + 1 / 2) + 1 / (2 * (σ : ℂ) + 1 / 2)) * cexp ((1 / 2 : ℂ) * R)
        + (-2) + (2 / ((σ : ℂ) + 1 / 2)) * cexp (-(σ : ℂ) * R)
        + (-1 / (2 * (σ : ℂ) + 1 / 2)) * cexp (-(2 * (σ : ℂ)) * R) := by
  have hc1 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hc2 := add_half_ne_zero hσ
  have hc3 := two_mul_add_half_ne_zero hσ
  unfold compensator
  rw [← intervalIntegral.integral_ofReal]
  have hcongr : (∫ x in (0 : ℝ)..R, ((Real.exp (x / 2) * trialKernel σ (R - x) : ℝ) : ℂ))
      = ∫ x in (0 : ℝ)..R, (cexp ((1 / 2 : ℂ) * x)
          - 2 * cexp (-(σ : ℂ) * R) * cexp (((σ : ℂ) + 1 / 2) * x)
          + cexp (-(2 * (σ : ℂ)) * R) * cexp ((2 * (σ : ℂ) + 1 / 2) * x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [trialKernel]
    push_cast
    have e1 : cexp (-(σ : ℂ) * ((R : ℂ) - x)) = cexp (-(σ : ℂ) * R) * cexp ((σ : ℂ) * x) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e2 : cexp ((x : ℂ) / 2) = cexp ((1 / 2 : ℂ) * x) := by congr 1; ring
    have e3 : cexp (((σ : ℂ) + 1 / 2) * x) = cexp ((σ : ℂ) * x) * cexp ((1 / 2 : ℂ) * x) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e4 : cexp ((2 * (σ : ℂ) + 1 / 2) * x)
        = cexp ((σ : ℂ) * x) * cexp ((σ : ℂ) * x) * cexp ((1 / 2 : ℂ) * x) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have e5 : cexp (-(2 * (σ : ℂ)) * R) = cexp (-(σ : ℂ) * R) * cexp (-(σ : ℂ) * R) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [e1, e2, e3, e4, e5]
    ring
  rw [hcongr]
  have j1 : IntervalIntegrable (fun x : ℝ ↦ cexp ((1 / 2 : ℂ) * x)) volume 0 R :=
    (by fun_prop : Continuous fun x : ℝ ↦ cexp ((1 / 2 : ℂ) * x)).intervalIntegrable _ _
  have j2 : IntervalIntegrable
      (fun x : ℝ ↦ 2 * cexp (-(σ : ℂ) * R) * cexp (((σ : ℂ) + 1 / 2) * x)) volume 0 R :=
    (by fun_prop : Continuous fun x : ℝ ↦
      2 * cexp (-(σ : ℂ) * R) * cexp (((σ : ℂ) + 1 / 2) * x)).intervalIntegrable _ _
  have j3 : IntervalIntegrable
      (fun x : ℝ ↦ cexp (-(2 * (σ : ℂ)) * R) * cexp ((2 * (σ : ℂ) + 1 / 2) * x)) volume 0 R :=
    (by fun_prop : Continuous fun x : ℝ ↦
      cexp (-(2 * (σ : ℂ)) * R) * cexp ((2 * (σ : ℂ) + 1 / 2) * x)).intervalIntegrable _ _
  have j12 : IntervalIntegrable (fun x : ℝ ↦ cexp ((1 / 2 : ℂ) * x)
      - 2 * cexp (-(σ : ℂ) * R) * cexp (((σ : ℂ) + 1 / 2) * x)) volume 0 R := j1.sub j2
  rw [intervalIntegral.integral_add j12 j3, intervalIntegral.integral_sub j1 j2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex hc1, integral_exp_mul_complex hc2, integral_exp_mul_complex hc3]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hA : cexp (-(σ : ℂ) * R) * cexp (((σ : ℂ) + 1 / 2) * R) = cexp ((1 / 2 : ℂ) * R) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hB : cexp (-(2 * (σ : ℂ)) * R) * cexp ((2 * (σ : ℂ) + 1 / 2) * R)
      = cexp ((1 / 2 : ℂ) * R) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination (-2 / ((σ : ℂ) + 1 / 2)) * hA + (1 / (2 * (σ : ℂ) + 1 / 2)) * hB

/-- **Laplace transform of the compensator.** For Re u > ½,
∫₀^∞ C_σ(R) e^{−uR} dR = 2σ² / (u (u+σ) (u+2σ)) / (u − ½). -/
lemma laplace_compensator {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : 1 / 2 < u.re) :
    ∫ R in Ioi (0 : ℝ), ((compensator σ R : ℝ) : ℂ) * cexp (-u * R)
      = 2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ)) / (u - 1 / 2) := by
  have hc2 := add_half_ne_zero hσ
  have hc3 := two_mul_add_half_ne_zero hσ
  have r1 : (1 / 2 - u).re < 0 := by simp; linarith
  have r2 : (-u).re < 0 := by simp; linarith
  have r3 : (-(σ : ℂ) - u).re < 0 := by simp; linarith
  have r4 : (-(2 * (σ : ℂ)) - u).re < 0 := by simp; linarith
  have n1 : u - 1 / 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have n2 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu; linarith
  have n3 : u + σ ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have n4 : u + 2 * σ ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have n1' : 1 / 2 - u ≠ 0 := by intro h; apply n1; linear_combination -h
  have n3' : -(σ : ℂ) - u ≠ 0 := by intro h; apply n3; linear_combination -h
  have n4' : -(2 * (σ : ℂ)) - u ≠ 0 := by intro h; apply n4; linear_combination -h
  set A1 : ℂ := 2 - 2 / ((σ : ℂ) + 1 / 2) + 1 / (2 * (σ : ℂ) + 1 / 2) with hA1
  set A2 : ℂ := 2 / ((σ : ℂ) + 1 / 2) with hA2
  set A3 : ℂ := -1 / (2 * (σ : ℂ) + 1 / 2) with hA3
  have hsplit : ∀ a : ℂ, ∀ R : ℝ, cexp ((a - u) * R) = cexp (a * R) * cexp (-u * R) := by
    intro a R; rw [← Complex.exp_add]; congr 1; ring
  have hpt : ∀ R : ℝ, ((compensator σ R : ℝ) : ℂ) * cexp (-u * R)
      = A1 * cexp ((1 / 2 - u) * R) + (-2) * cexp (-u * R)
        + A2 * cexp ((-(σ : ℂ) - u) * R) + A3 * cexp ((-(2 * (σ : ℂ)) - u) * R) := by
    intro R
    rw [compensator_eq hσ R, hsplit (1 / 2) R, hsplit (-(σ : ℂ)) R, hsplit (-(2 * (σ : ℂ))) R]
    ring
  simp_rw [hpt]
  have i1 := (integrableOn_exp_mul_complex_Ioi r1 0).const_mul A1
  have i2 := (integrableOn_exp_mul_complex_Ioi r2 0).const_mul (-2)
  have i3 := (integrableOn_exp_mul_complex_Ioi r3 0).const_mul A2
  have i4 := (integrableOn_exp_mul_complex_Ioi r4 0).const_mul A3
  have i12 : IntegrableOn (fun R : ℝ ↦ A1 * cexp ((1 / 2 - u) * R) + (-2) * cexp (-u * R))
      (Ioi 0) := i1.add i2
  have i123 : IntegrableOn (fun R : ℝ ↦ A1 * cexp ((1 / 2 - u) * R) + (-2) * cexp (-u * R)
      + A2 * cexp ((-(σ : ℂ) - u) * R)) (Ioi 0) := i12.add i3
  rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_exp_mul_complex_Ioi r1, integral_exp_mul_complex_Ioi r2,
    integral_exp_mul_complex_Ioi r3, integral_exp_mul_complex_Ioi r4]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hA1, hA2, hA3]
  -- Name every denominator as an atom, clear them, then substitute back.
  set p : ℂ := (σ : ℂ) + 1 / 2 with hp
  set q : ℂ := 2 * (σ : ℂ) + 1 / 2 with hq
  set d1 : ℂ := 1 / 2 - u with hd1
  set d3 : ℂ := -(σ : ℂ) - u with hd3
  set d4 : ℂ := -(2 * (σ : ℂ)) - u with hd4
  set e : ℂ := u - 1 / 2 with he
  set g1 : ℂ := u + σ with hg1
  set g2 : ℂ := u + 2 * σ with hg2
  field_simp
  simp only [hp, hq, hd1, hd3, hd4, he, hg1, hg2]
  ring

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.compensator_eq
#print axioms RHFormalization.TrialEnergy.laplace_compensator
