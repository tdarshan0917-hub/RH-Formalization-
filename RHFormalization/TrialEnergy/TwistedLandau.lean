import RHFormalization.TrialEnergy.WeightedSpikes
import RHFormalization.TrialEnergy.LandauResidue

/-!
# Twisted trial energy, piece T2: Landau's hypotheses for the non-split filtered energy

Let χ be a nontrivial real Dirichlet character mod N (e.g. the quadratic character of Q(√−d)) and
put c(n) = 1 − χ(n) ∈ [0, 2], the non-split weight. The filtered energy is P_{σ,c} (piece T1).

Here Landau's lemma is applied to E(v) = P_{σ,c}(v) e^{−v} (shift θ = 1 instead of 1/2). Then
∫₀^∞ E(v) e^{(1−s)v} dv is the T1 transform at u = s, and

  Φ(s) = M_σ(s) · ( −Z′/Z(s + 1/2) + L′/L(s + 1/2, χ) ),       Z(s) = (s − 1)ζ(s).

The shift puts every pole of M_σ at Re s ≤ 0, so all poles of Φ with Re s > 0 come from zeros
of Z or L(·, χ), with residue M_σ(ρ) · (ord_{ρ+1/2} L − ord_{ρ+1/2} Z). No nonvanishing of
L(1/2, χ) is needed. Result: `isPolar_twisted`.
-/

open MeasureTheory Set Complex ArithmeticFunction Filter Topology

namespace RHFormalization.TrialEnergy

variable {N : ℕ} [NeZero N]

/-- The non-split weight c(n) = 1 − Re χ(n). -/
noncomputable def twistWeight (χ : DirichletCharacter ℂ N) (n : ℕ) : ℝ := 1 - (χ n).re

lemma abs_twistWeight_le (χ : DirichletCharacter ℂ N) (n : ℕ) : |twistWeight χ n| ≤ 2 := by
  unfold twistWeight
  have h1 : |(χ n).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

lemma twistWeight_mul_vonMangoldt (χ : DirichletCharacter ℂ N) (hreal : ∀ n : ℕ, (χ n).im = 0) :
    (fun n ↦ (twistWeight χ n : ℂ) * ((Λ n : ℝ) : ℂ))
      = (fun n : ℕ ↦ ((Λ n : ℝ) : ℂ)) - (fun n : ℕ ↦ χ n * ((Λ n : ℝ) : ℂ)) := by
  funext n
  have hc : (((χ n).re : ℝ) : ℂ) = χ n := Complex.ext (by simp) (by simp [hreal n])
  simp only [Pi.sub_apply, twistWeight]
  push_cast
  rw [hc]
  ring

/-- Σ (1 − χ(n)) Λ(n) n^{−s} = 1/(s − 1) − Z′/Z(s) + L′/L(s, χ) for Re s > 1. -/
lemma LSeries_twistWeight {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hreal : ∀ n : ℕ, (χ n).im = 0) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (twistWeight χ n : ℂ) * ((Λ n : ℝ) : ℂ)) s
      = 1 / (s - 1) - logDeriv zetaEntire s + logDeriv (entireL χ) s := by
  have hχs := LSeriesHasSum_mul_vonMangoldt χ hs
  have hL := hχs.LSeries_eq
  rw [if_neg hχ, zero_div, zero_sub] at hL
  rw [twistWeight_mul_vonMangoldt χ hreal,
    LSeries_sub (LSeriesSummable_vonMangoldt hs) hχs.LSeriesSummable,
    LSeries_vonMangoldt_eq_zetaEntire hs, hL]
  ring

/-- Landau's input for the filtered energy: E(v) = P_{σ,c}(v) e^{−v}. -/
noncomputable def twistE (σ : ℝ) (c : ℕ → ℝ) (v : ℝ) : ℝ := twistedEnergy σ c v * Real.exp (-v)

/-- Landau's Φ for the filtered energy. -/
noncomputable def twistPhi (σ : ℝ) (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  windowM σ s * (-logDeriv zetaEntire (s + 1 / 2) + logDeriv (entireL χ) (s + 1 / 2))

/-- Residue data for the filtered energy. -/
noncomputable def twistRes (σ : ℝ) (χ : DirichletCharacter ℂ N) (ρ : ℂ) : ℂ :=
  windowM σ ρ * (-((analyticOrderNatAt zetaEntire (ρ + 1 / 2) : ℕ) : ℂ)
    + ((analyticOrderNatAt (entireL χ) (ρ + 1 / 2) : ℕ) : ℂ))

lemma twistPhi_eq_integral {σ : ℝ} (hσ : 0 < σ) {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hreal : ∀ n : ℕ, (χ n).im = 0) {s : ℂ} (hs : 1 / 2 < s.re) :
    twistPhi σ χ s
      = ∫ v in Ioi (0 : ℝ), ((twistE σ (twistWeight χ) v : ℝ) : ℂ) * cexp ((1 - s) * v) := by
  have hpt : ∀ v : ℝ, ((twistE σ (twistWeight χ) v : ℝ) : ℂ) * cexp ((1 - s) * v)
      = ((twistedEnergy σ (twistWeight χ) v : ℝ) : ℂ) * cexp (-s * v) := by
    intro v
    unfold twistE
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hpt]
  have hs1 : 1 < (s + 1 / 2).re := by simp; linarith
  rw [laplace_twistedEnergy hσ hs (fun n ↦ abs_twistWeight_le χ n),
    LSeries_twistWeight hχ hreal hs1, show s + 1 / 2 - 1 = s - 1 / 2 by ring]
  unfold twistPhi windowM
  ring

lemma measurable_twistE {σ : ℝ} (hσ : 0 < σ) (c : ℕ → ℝ) : Measurable (twistE σ c) := by
  have h : twistE σ c = fun v ↦ (weightedPrimePart σ c v - compensator σ v) * Real.exp (-v) := by
    funext v; rfl
  rw [h]
  exact ((measurable_weightedPrimePart σ c).sub (continuous_compensator hσ).measurable).mul
    (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-v)).measurable

lemma abs_twistE_le {σ : ℝ} (hσ : 0 < σ) {c : ℕ → ℝ} {B : ℝ} (hc : ∀ n, |c n| ≤ B)
    {v : ℝ} (hv : 0 ≤ v) : |twistE σ c v| ≤ (B + 1) * Real.exp v := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hc 0)
  have hT : trialEnergy σ v = (∑' n, spike σ n v) - compensator σ v := by
    simp only [trialEnergy_eq_tsum_spike, compensator]
  have hTE : trialEnergy σ v
      = (∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊,
          (Λ n : ℝ) / Real.sqrt n * trialKernel σ (v - Real.log n)) - compensator σ v := rfl
  have hS : (∑' n, spike σ n v) ≤ v * Real.exp v := by
    have := primePart_le (σ := σ) hσ.le hv
    linarith
  have hW := abs_weightedPrimePart_le σ hc v
  have hC0 := compensator_nonneg (σ := σ) hσ.le hv
  have hC1 := compensator_le (σ := σ) hσ.le hv
  have hhalf : Real.exp (v / 2) ≤ Real.exp v := Real.exp_le_exp.mpr (by linarith)
  have hvle : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
  have hab : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
  have hbound : |twistedEnergy σ c v| ≤ (B + 1) * (v * Real.exp v) := by
    unfold twistedEnergy
    have h1 : |weightedPrimePart σ c v| ≤ B * (v * Real.exp v) :=
      hW.trans (mul_le_mul_of_nonneg_left hS hB)
    have h2 : compensator σ v ≤ v * Real.exp v :=
      hC1.trans (mul_le_mul_of_nonneg_left hhalf hv)
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith [h1.1, h1.2]
  unfold twistE
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |twistedEnergy σ c v| * Real.exp (-v)
      ≤ (B + 1) * (v * Real.exp v) * Real.exp (-v) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = (B + 1) * v * (Real.exp v * Real.exp (-v)) := by ring
    _ = (B + 1) * v := by rw [hab]; ring
    _ ≤ (B + 1) * Real.exp v := mul_le_mul_of_nonneg_left hvle (by linarith)

/-- s ↦ f(s + 1/2) is analytic everywhere if f is. -/
lemma analyticAt_shift_half {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (x : ℂ) :
    AnalyticAt ℂ (fun z ↦ f (z + 1 / 2)) x :=
  AnalyticAt.comp (f := fun z : ℂ ↦ z + 1 / 2) (hf (x + 1 / 2))
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z + 1 / 2) x)

lemma meromorphicAt_logDeriv_shift {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (x : ℂ) :
    MeromorphicAt (fun z ↦ logDeriv f (z + 1 / 2)) x := by
  have e : (fun z ↦ logDeriv f (z + 1 / 2)) = fun z ↦ deriv f (z + 1 / 2) / f (z + 1 / 2) := rfl
  rw [e]
  exact (analyticAt_shift_half (fun z ↦ (hf z).deriv) x).meromorphicAt.div
    (analyticAt_shift_half hf x).meromorphicAt

lemma analyticAt_logDeriv_shift {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) {x : ℂ}
    (hx : f (x + 1 / 2) ≠ 0) : AnalyticAt ℂ (fun z ↦ logDeriv f (z + 1 / 2)) x := by
  have e : (fun z ↦ logDeriv f (z + 1 / 2)) = fun z ↦ deriv f (z + 1 / 2) / f (z + 1 / 2) := rfl
  rw [e]
  exact (analyticAt_shift_half (fun z ↦ (hf z).deriv) x).div (analyticAt_shift_half hf x) hx

lemma windowM_den_ne_zero' {σ : ℝ} (hσ : 0 < σ) {s : ℂ} (hs : 0 < s.re) :
    s * (s + σ) * (s + 2 * σ) ≠ 0 := by
  have h1 : s ≠ 0 := fun h ↦ by rw [h] at hs; simp at hs
  have h2 : s + σ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have h3 : s + 2 * σ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

lemma analyticAt_windowM {σ : ℝ} (hσ : 0 < σ) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (windowM σ) s := by
  unfold windowM
  exact analyticAt_const.div (by fun_prop) (windowM_den_ne_zero' hσ hs)

lemma meromorphic_twistPhi (σ : ℝ) (χ : DirichletCharacter ℂ N) : Meromorphic (twistPhi σ χ) := by
  intro x
  have hW : MeromorphicAt (windowM σ) x := by
    unfold windowM
    fun_prop
  have hZ := meromorphicAt_logDeriv_shift (analyticAt_entireL (1 : DirichletCharacter ℂ 1)) x
  have hL := meromorphicAt_logDeriv_shift (analyticAt_entireL χ) x
  exact hW.mul (hZ.neg.add hL)

lemma analyticOnNhd_sub_one_mul_twistPhi {σ : ℝ} (hσ : 0 < σ) (χ : DirichletCharacter ℂ N) :
    AnalyticOnNhd ℂ (fun s ↦ (s - 1) * twistPhi σ χ s) {s | 1 ≤ s.re} := by
  intro s hs
  have hs' : 1 ≤ s.re := hs
  have hre : 1 ≤ (s + 1 / 2).re := by simp; linarith
  have hW := analyticAt_windowM hσ (s := s) (by linarith)
  have hZ := analyticAt_logDeriv_shift (analyticAt_entireL (1 : DirichletCharacter ℂ 1))
    (x := s) (entireL_ne_zero _ hre)
  have hL := analyticAt_logDeriv_shift (analyticAt_entireL χ) (x := s) (entireL_ne_zero χ hre)
  have hΦ : AnalyticAt ℂ (twistPhi σ χ) s := hW.mul (hZ.neg.add hL)
  fun_prop

/-- (z − ρ) · f′/f(z + 1/2) → ord_{ρ+1/2} f, for f = `entireL` of any character. -/
lemma tendsto_sub_mul_logDeriv_shift {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) (ρ : ℂ) :
    Tendsto (fun z ↦ (z - ρ) * logDeriv (entireL ψ) (z + 1 / 2)) (𝓝[≠] ρ)
      (𝓝 ((analyticOrderNatAt (entireL ψ) (ρ + 1 / 2) : ℕ) : ℂ)) := by
  have h := (tendsto_sub_mul_logDeriv_entireL ψ (s := ρ + 1 / 2)).2
  simp only [add_zero] at h
  have hmap : Tendsto (fun z : ℂ ↦ z + 1 / 2) (𝓝[≠] ρ) (𝓝[≠] (ρ + 1 / 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((by fun_prop : Continuous fun z : ℂ ↦ z + 1 / 2).tendsto ρ).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
      intro e
      exact hz (by linear_combination e)
  refine (h.comp hmap).congr (fun z ↦ ?_)
  show (z + 1 / 2 - (ρ + 1 / 2)) * logDeriv (entireL ψ) (z + 1 / 2)
    = (z - ρ) * logDeriv (entireL ψ) (z + 1 / 2)
  congr 1
  ring

lemma tendsto_twistRes {σ : ℝ} (hσ : 0 < σ) (χ : DirichletCharacter ℂ N) {ρ : ℂ}
    (hρ : 0 < ρ.re) :
    Tendsto (fun z ↦ (z - ρ) * twistPhi σ χ z) (𝓝[≠] ρ) (𝓝 (twistRes σ χ ρ)) := by
  have hW := analyticAt_windowM hσ hρ
  have hZ := tendsto_sub_mul_logDeriv_shift (1 : DirichletCharacter ℂ 1) ρ
  have hL := tendsto_sub_mul_logDeriv_shift χ ρ
  have hlim := (hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hZ.neg.add hL)
  refine hlim.congr (fun z ↦ ?_)
  unfold twistPhi
  ring

/-- **Landau's hypothesis holds for the non-split filtered energy.** -/
theorem isPolar_twisted {σ : ℝ} (hσ : 0 < σ) {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hreal : ∀ n : ℕ, (χ n).im = 0) :
    IsPolar (twistE σ (twistWeight χ)) (twistRes σ χ) :=
  ⟨measurable_twistE hσ _, 3, twistPhi σ χ, meromorphic_twistPhi σ χ,
    fun v hv ↦ by linarith [abs_twistE_le hσ (fun n ↦ abs_twistWeight_le χ n) hv],
    fun s hs ↦ twistPhi_eq_integral hσ hχ hreal (by linarith),
    analyticOnNhd_sub_one_mul_twistPhi hσ χ,
    fun ρ hρ ↦ tendsto_twistRes hσ χ hρ⟩

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.LSeries_twistWeight
#print axioms RHFormalization.TrialEnergy.twistPhi_eq_integral
#print axioms RHFormalization.TrialEnergy.abs_twistE_le
#print axioms RHFormalization.TrialEnergy.isPolar_twisted
