import RHFormalization.TrialEnergy.LandauGrowth
import RHFormalization.TrialEnergy.TrialLaplace
import RHFormalization.Vendor.GRH.Lib.Analytic.Landau.PolarLandau

/-!
# Trial energy, piece 4b-2: Landau's transform of E is M_σ(s − 1/2) · (−logDeriv((s−1)ζ))

Write Z(s) = (s − 1)ζ(s), the entire function grh-lean calls `entireL 1` (trivial character mod 1).
For Re s > 1, Σ Λ(n) n^{−s} = 1/(s − 1) − Z′/Z(s). Combined with piece 2 at u = s − 1/2:

  ∫₀^∞ E(v) e^{(1−s)v} dv = M_σ(s − 1/2) · (−Z′/Z(s))      (Re s > 1),

where E(v) = P_σ(v) e^{−v/2}. The right side, `landauPhi σ s`, is the meromorphic function Φ in
Landau's hypothesis `IsPolar`: its poles in Re s > 0 are the zeros of Z (i.e. of ζ, since the
pole of ζ at 1 is cancelled) and the poles of M_σ(s − 1/2).
-/

open MeasureTheory Set Complex ArithmeticFunction

namespace RHFormalization.TrialEnergy

/-- The window multiplier M_σ(u) = 2σ² / (u (u+σ) (u+2σ)). -/
noncomputable def windowM (σ : ℝ) (u : ℂ) : ℂ := 2 * (σ : ℂ) ^ 2 / (u * (u + σ) * (u + 2 * σ))

/-- Z(s) = (s − 1) ζ(s), entire: grh-lean's `entireL` at the trivial character mod 1. -/
noncomputable abbrev zetaEntire : ℂ → ℂ := entireL (1 : DirichletCharacter ℂ 1)

/-- Landau's Φ for the trial energy: Φ(s) = M_σ(s − 1/2) · (−Z′/Z(s)). -/
noncomputable def landauPhi (σ : ℝ) (s : ℂ) : ℂ :=
  windowM σ (s - 1 / 2) * (-logDeriv zetaEntire s)

lemma LSeries_vonMangoldt_eq_zetaEntire {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ ((Λ n : ℝ) : ℂ)) s = 1 / (s - 1) - logDeriv zetaEntire s := by
  have h := (LSeriesHasSum_mul_vonMangoldt (1 : DirichletCharacter ℂ 1) hs).LSeries_eq
  rw [if_pos rfl] at h
  show _ = 1 / (s - 1) - logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s
  rw [← h]
  congr 1
  funext n
  rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]

/-- **Landau's transform hypothesis.** For Re s > 1,
Φ(s) = ∫₀^∞ E(v) e^{(1−s)v} dv. -/
lemma landauPhi_eq_integral {σ : ℝ} (hσ : 0 < σ) {s : ℂ} (hs : 1 < s.re) :
    landauPhi σ s = ∫ v in Ioi (0 : ℝ), ((landauE σ v : ℝ) : ℂ) * cexp ((1 - s) * v) := by
  have hu : 1 / 2 < (s - 1 / 2).re := by simp; linarith
  have hpt : ∀ v : ℝ, ((landauE σ v : ℝ) : ℂ) * cexp ((1 - s) * v)
      = ((trialEnergy σ v : ℝ) : ℂ) * cexp (-(s - 1 / 2) * v) := by
    intro v
    unfold landauE
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hpt]
  rw [laplace_trialEnergy hσ hu, show s - 1 / 2 + 1 / 2 = s by ring,
    LSeries_vonMangoldt_eq_zetaEntire hs, show s - 1 / 2 - 1 / 2 = s - 1 by ring]
  unfold landauPhi windowM
  ring

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.LSeries_vonMangoldt_eq_zetaEntire
#print axioms RHFormalization.TrialEnergy.landauPhi_eq_integral
