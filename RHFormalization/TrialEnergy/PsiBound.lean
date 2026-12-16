import RHFormalization.TrialEnergy.Weight

/-!
# Trial energy, piece 3b: a one-sided ψ bound bounds P_σ from above

With φ the weight of piece 3a, each prime power n ≤ e^R contributes
  Λ(n) n^{−1/2} k_σ(R − log n) = Λ(n) φ(log n) = Λ(n) ∫_{log n}^R (−φ′),
so the prime part is ∫₀^R (−φ′(x)) ψ_<(x) dx with ψ_<(x) = Σ_{log n < x} Λ(n) ≤ ψ(e^x).
Together with C_σ(R) = ∫₀^R e^x (−φ′) − k_σ(R) (piece 3a) and 0 ≤ −φ′ ≤ e^{−x/2}(1+σ)/2:

  if ψ(t) ≤ t + C √t (log t)^k for all t ≥ 1, then
  P_σ(R) ≤ 1 + C (1+σ)/2 · R^{k+1}/(k+1)   for all R ≥ 0.

This is the engine slot's input to Landau: polynomial growth of P_σ in R.
-/

open MeasureTheory Set intervalIntegral ArithmeticFunction

namespace RHFormalization.TrialEnergy

/-- Chebyshev's ψ(t) = Σ_{1 ≤ n ≤ t} Λ(n). -/
noncomputable def chebPsi (t : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Λ n : ℝ)

lemma weight_self (σ R : ℝ) : weight σ R R = 0 := by simp [weight, trialKernel]

lemma intervalIntegrable_indicator_negWeightDeriv (σ R a b c : ℝ) :
    IntervalIntegrable ((Ioi a).indicator (negWeightDeriv σ R)) volume b c :=
  intervalIntegrable_iff.mpr
    ((intervalIntegrable_iff.mp ((continuous_negWeightDeriv σ R).intervalIntegrable b c)).indicator
      measurableSet_Ioi)

/-- ∫₀^R 1_{x > a} (−φ′(x)) dx = φ(a) for 0 ≤ a ≤ R. -/
lemma integral_indicator_negWeightDeriv {σ R a : ℝ} (ha0 : 0 ≤ a) (haR : a ≤ R) :
    ∫ x in (0 : ℝ)..R, (Ioi a).indicator (negWeightDeriv σ R) x = weight σ R a := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_indicator_negWeightDeriv σ R a 0 a)
    (intervalIntegrable_indicator_negWeightDeriv σ R a a R)]
  have h1 : ∫ x in (0 : ℝ)..a, (Ioi a).indicator (negWeightDeriv σ R) x = 0 := by
    have hEq : EqOn ((Ioi a).indicator (negWeightDeriv σ R)) (fun _ ↦ (0 : ℝ)) (uIcc 0 a) := by
      intro x hx
      rw [uIcc_of_le ha0] at hx
      simp [Set.indicator_apply, not_lt.mpr hx.2]
    rw [intervalIntegral.integral_congr hEq]
    simp
  have h2 : ∫ x in a..R, (Ioi a).indicator (negWeightDeriv σ R) x
      = ∫ x in a..R, negWeightDeriv σ R x := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun x hx ↦ ?_)
    rw [uIoc_of_le haR] at hx
    exact Set.indicator_of_mem (mem_Ioi.mpr hx.1) _
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := R) (f := weight σ R)
    (f' := fun x ↦ -(negWeightDeriv σ R x)) (fun x _ ↦ hasDerivAt_weight σ R x)
    ((continuous_negWeightDeriv σ R).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, weight_self] at h3
  rw [h1, h2]
  linarith

lemma log_mem_of_mem_Icc {R : ℝ} {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊) :
    0 ≤ Real.log n ∧ Real.log n ≤ R := by
  rw [Finset.mem_Icc] at hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
  have h2 : (n : ℝ) ≤ Real.exp R :=
    le_trans (by exact_mod_cast hn.2) (Nat.floor_le (Real.exp_pos R).le)
  refine ⟨Real.log_nonneg h1, ?_⟩
  calc Real.log n ≤ Real.log (Real.exp R) := Real.log_le_log (by linarith) h2
    _ = R := Real.log_exp R

lemma inv_sqrt_eq_exp (n : ℕ) (hn : 1 ≤ n) :
    1 / Real.sqrt n = Real.exp ((-1 / 2 : ℝ) * Real.log n) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hmul : Real.exp ((-1 / 2 : ℝ) * Real.log n) * Real.sqrt n = 1 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, ← Real.exp_add,
      show (-1 / 2 : ℝ) * Real.log n + Real.log n * (1 / 2) = 0 by ring, Real.exp_zero]
  rw [div_eq_iff hne]
  exact hmul.symm

/-- **The prime part as an integral against −φ′.** -/
lemma primePart_eq_integral (σ R : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
        (Λ n : ℝ) / Real.sqrt n * trialKernel σ (R - Real.log n))
      = ∫ x in (0 : ℝ)..R, ∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
          (Λ n : ℝ) * (Ioi (Real.log n)).indicator (negWeightDeriv σ R) x := by
  have hint : ∀ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊, IntervalIntegrable
      (fun x ↦ (Λ n : ℝ) * (Ioi (Real.log n)).indicator (negWeightDeriv σ R) x) volume 0 R :=
    fun n _ ↦ (intervalIntegrable_indicator_negWeightDeriv σ R _ 0 R).const_mul _
  rw [show (∫ x in (0 : ℝ)..R, ∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
          (Λ n : ℝ) * (Ioi (Real.log n)).indicator (negWeightDeriv σ R) x)
        = ∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
          ∫ x in (0 : ℝ)..R, (Λ n : ℝ) * (Ioi (Real.log n)).indicator (negWeightDeriv σ R) x by
      first
        | exact intervalIntegral.integral_finsetSum hint
        | exact intervalIntegral.integral_finset_sum hint]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨h0, hR⟩ := log_mem_of_mem_Icc hn
  rw [intervalIntegral.integral_const_mul, integral_indicator_negWeightDeriv h0 hR, weight,
    ← inv_sqrt_eq_exp n (Finset.mem_Icc.mp hn).1]
  ring

lemma intervalIntegrable_primeIntegrand (σ R : ℝ) :
    IntervalIntegrable (fun x ↦ ∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
      (Λ n : ℝ) * (Ioi (Real.log n)).indicator (negWeightDeriv σ R) x) volume 0 R := by
  have h := IntervalIntegrable.sum (Finset.Icc 1 ⌊Real.exp R⌋₊)
    (f := fun n x ↦ (Λ n : ℝ) * (Ioi (Real.log n)).indicator (negWeightDeriv σ R) x)
    (fun n _ ↦ (intervalIntegrable_indicator_negWeightDeriv σ R _ 0 R).const_mul _)
  have hfun : (∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
        fun x ↦ (Λ n : ℝ) * (Ioi (Real.log n)).indicator (negWeightDeriv σ R) x)
      = fun x ↦ ∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
        (Λ n : ℝ) * (Ioi (Real.log n)).indicator (negWeightDeriv σ R) x := by
    funext x
    simp only [Finset.sum_apply]
  rw [hfun] at h
  exact h

/-- Pointwise: the prime integrand is at most e^x (−φ′(x)) + C(1+σ)/2 · x^k. -/
lemma primeIntegrand_le {σ C : ℝ} {k : ℕ} (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (hψ : ∀ t : ℝ, 1 ≤ t → chebPsi t ≤ t + C * Real.sqrt t * Real.log t ^ k)
    {R x : ℝ} (hx0 : 0 ≤ x) (hxR : x ≤ R) :
    (∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
        (Λ n : ℝ) * (Ioi (Real.log n)).indicator (negWeightDeriv σ R) x)
      ≤ Real.exp x * negWeightDeriv σ R x + C * (1 + σ) / 2 * x ^ k := by
  have hW0 := negWeightDeriv_nonneg (σ := σ) (R := R) hσ hxR
  have hWle := negWeightDeriv_le (σ := σ) (R := R) hσ hxR
  -- rewrite the sum as φ'-weight times the truncated ψ
  have hsum : (∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
        (Λ n : ℝ) * (Ioi (Real.log n)).indicator (negWeightDeriv σ R) x)
      = negWeightDeriv σ R x * ∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
          (if Real.log n < x then (Λ n : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Set.indicator_apply, Set.mem_Ioi]
    split_ifs <;> ring
  -- the truncated ψ is at most ψ(e^x)
  have hpsi : (∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊, (if Real.log n < x then (Λ n : ℝ) else 0))
      ≤ chebPsi (Real.exp x) := by
    rw [← Finset.sum_filter, chebPsi]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hpos : (0 : ℝ) < n := by exact_mod_cast hn.1.1
      have hlt : (n : ℝ) < Real.exp x := (Real.log_lt_iff_lt_exp hpos).mp hn.2
      rw [Finset.mem_Icc]
      exact ⟨hn.1.1, Nat.le_floor hlt.le⟩
    · intro n _ _
      exact vonMangoldt_nonneg
  have hex : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hb := hψ (Real.exp x) hex
  rw [Real.log_exp] at hb
  have hsq : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
    rw [show Real.exp x = Real.exp (x / 2) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
    exact Real.sqrt_sq (Real.exp_pos _).le
  rw [hsq] at hb
  have hcancel : Real.exp ((-1 / 2 : ℝ) * x) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add, show (-1 / 2 : ℝ) * x + x / 2 = 0 by ring, Real.exp_zero]
  have hxk : 0 ≤ x ^ k := pow_nonneg hx0 k
  have hE2 : 0 ≤ Real.exp (x / 2) := (Real.exp_pos _).le
  rw [hsum]
  calc negWeightDeriv σ R x * ∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
          (if Real.log n < x then (Λ n : ℝ) else 0)
      ≤ negWeightDeriv σ R x * (Real.exp x + C * Real.exp (x / 2) * x ^ k) :=
        mul_le_mul_of_nonneg_left (hpsi.trans hb) hW0
    _ = Real.exp x * negWeightDeriv σ R x
          + negWeightDeriv σ R x * (C * Real.exp (x / 2) * x ^ k) := by ring
    _ ≤ Real.exp x * negWeightDeriv σ R x
          + Real.exp ((-1 / 2 : ℝ) * x) * ((1 + σ) / 2) * (C * Real.exp (x / 2) * x ^ k) := by
        have : 0 ≤ C * Real.exp (x / 2) * x ^ k := by positivity
        nlinarith
    _ = Real.exp x * negWeightDeriv σ R x + C * (1 + σ) / 2 * x ^ k := by
        rw [show Real.exp ((-1 / 2 : ℝ) * x) * ((1 + σ) / 2) * (C * Real.exp (x / 2) * x ^ k)
            = (Real.exp ((-1 / 2 : ℝ) * x) * Real.exp (x / 2)) * (C * (1 + σ) / 2 * x ^ k) by ring,
          hcancel]
        ring

lemma trialKernel_le_one {σ R : ℝ} (hσ : 0 ≤ σ) (hR : 0 ≤ R) : trialKernel σ R ≤ 1 := by
  unfold trialKernel
  have h0 : 0 < Real.exp (-σ * R) := Real.exp_pos _
  have h1 : Real.exp (-σ * R) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith

/-- **Engine slot, analytic half.** A one-sided bound ψ(t) ≤ t + C √t (log t)^k for t ≥ 1
gives P_σ(R) ≤ 1 + C (1+σ)/2 · R^{k+1}/(k+1) for every R ≥ 0. -/
theorem trialEnergy_le_of_psi {σ C : ℝ} {k : ℕ} (hσ : 0 < σ) (hC : 0 ≤ C)
    (hψ : ∀ t : ℝ, 1 ≤ t → chebPsi t ≤ t + C * Real.sqrt t * Real.log t ^ k)
    {R : ℝ} (hR : 0 ≤ R) :
    trialEnergy σ R ≤ 1 + C * (1 + σ) / 2 * (R ^ (k + 1) / (k + 1)) := by
  have hcomp := compensator_eq_integral_negWeightDeriv σ R
  have hTE : trialEnergy σ R
      = (∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
          (Λ n : ℝ) / Real.sqrt n * trialKernel σ (R - Real.log n)) - compensator σ R := rfl
  rw [hTE, primePart_eq_integral, hcomp]
  have hA : IntervalIntegrable (fun x ↦ Real.exp x * negWeightDeriv σ R x) volume 0 R :=
    (Real.continuous_exp.mul (continuous_negWeightDeriv σ R)).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun x : ℝ ↦ C * (1 + σ) / 2 * x ^ k) volume 0 R :=
    (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hR (intervalIntegrable_primeIntegrand σ R) (hA.add hB)
    (fun x hx ↦ primeIntegrand_le hσ.le hC hψ hx.1 hx.2)
  rw [intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul,
    integral_pow] at hmono
  have hk := trialKernel_le_one (σ := σ) hσ.le hR
  have hz : (0 : ℝ) ^ (k + 1) = 0 := by simp
  rw [hz, sub_zero] at hmono
  linarith

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.integral_indicator_negWeightDeriv
#print axioms RHFormalization.TrialEnergy.primePart_eq_integral
#print axioms RHFormalization.TrialEnergy.primeIntegrand_le
#print axioms RHFormalization.TrialEnergy.trialEnergy_le_of_psi
