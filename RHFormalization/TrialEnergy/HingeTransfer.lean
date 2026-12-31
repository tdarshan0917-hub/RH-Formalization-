import RHFormalization.TrialEnergy.WeightedSpikes

/-!
# Trial energy, bridge B1: the twisted energy at σ = 1/2 as a hinge average

At σ = 1/2 the window is k(R − log n) = (1 − √(n/X))² with X = e^R, so the weighted energy is

  P_{1/2,c}(log X) = Σ_{n ≤ X} c(n) Λ(n) f_X(n) − ∫₁^X f_X(t) dt,
  f_X(t) = t^{−1/2} (1 − √(t/X))².

Since f_X(X) = f_X'(X) = 0, two integrations by parts turn every point mass and the mean density
into hinges (t − n)⁺ against the kernel

  K_X(t) = f_X''(t) = 3 / (4 t² √t) − 1 / (4 X t √t)   (≥ 0 on [1, X]),

giving the exact identity, for every weight c and every X ≥ 1,

  P_{1/2,c}(log X) = ∫₁^X K_X(t) A_c(t) dt,
  A_c(t) = Σ_{n ≤ t} c(n) Λ(n) (t − n) − (t − 1)² / 2.

This is the first step of the reduction of the twisted endpoint to a one-sided bound on the
stage sums C_m (GPT note, 25 Dec 2026, eq. (2)). No estimate is used here: it is an identity.
-/

open MeasureTheory Set ArithmeticFunction

namespace RHFormalization.TrialEnergy

/-- f_X(t) = 1/√t − 2/√X + √t/X = t^{−1/2} (1 − √(t/X))². -/
noncomputable def fpart (X t : ℝ) : ℝ := (Real.sqrt t)⁻¹ - 2 / Real.sqrt X + Real.sqrt t / X

/-- f_X'(t). -/
noncomputable def dfpart (X t : ℝ) : ℝ := -(2 * t * Real.sqrt t)⁻¹ + (2 * X * Real.sqrt t)⁻¹

/-- The hinge kernel K_X(t) = f_X''(t). -/
noncomputable def hingeKernel (X t : ℝ) : ℝ :=
  3 * (4 * t ^ 2 * Real.sqrt t)⁻¹ - (4 * X * t * Real.sqrt t)⁻¹

/-- An antiderivative of f_X. -/
noncomputable def Fint (X t : ℝ) : ℝ :=
  2 * Real.sqrt t - t * (2 / Real.sqrt X) + 2 / 3 * (t * Real.sqrt t) / X

/-- The hinge discrepancy A_c(t) = Σ_{n ≤ t} c(n) Λ(n) (t − n) − (t − 1)²/2. -/
noncomputable def hingeA (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  (∑ n ∈ Finset.range (⌊t⌋₊ + 1), c n * Λ n * (t - n)) - (t - 1) ^ 2 / 2

private lemma hd_id (t : ℝ) : HasDerivAt (fun y : ℝ ↦ y) 1 t := hasDerivAt_id t

private lemma hd_sub (t a : ℝ) : HasDerivAt (fun y : ℝ ↦ y - a) 1 t :=
  (hasDerivAt_id t).sub_const a

lemma hinge_uIcc_subset {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : Set.uIcc u v ⊆ Set.Ioi 0 := by
  intro x hx
  rcases Set.mem_uIcc.mp hx with h | h
  · exact lt_of_lt_of_le hu h.1
  · exact lt_of_lt_of_le hv h.1

lemma fpart_self {X : ℝ} (hX : 0 < X) : fpart X X = 0 := by
  unfold fpart
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ X = s ^ 2 :=
    ⟨Real.sqrt X, Real.sqrt_pos.mpr hX, (Real.sq_sqrt hX.le).symm⟩
  rw [Real.sqrt_sq hs.le]
  have hs' : s ≠ 0 := hs.ne'
  first | (field_simp; ring) | field_simp

lemma dfpart_self (X : ℝ) : dfpart X X = 0 := by
  unfold dfpart
  ring

lemma hasDerivAt_fpart {X t : ℝ} (hX : 0 < X) (ht : 0 < t) :
    HasDerivAt (fpart X) (dfpart X t) t := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt y) (1 / (2 * Real.sqrt t)) t :=
    Real.hasDerivAt_sqrt ht.ne'
  have h := ((h2.inv hs).sub_const (2 / Real.sqrt X)).add (h2.div_const X)
  refine h.congr_deriv ?_
  unfold dfpart
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ t = s ^ 2 :=
    ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, (Real.sq_sqrt ht.le).symm⟩
  rw [Real.sqrt_sq hs0.le]
  have hs' : s ≠ 0 := hs0.ne'
  have hX' : X ≠ 0 := hX.ne'
  first | (field_simp; ring) | field_simp

lemma hasDerivAt_dfpart {X t : ℝ} (hX : 0 < X) (ht : 0 < t) :
    HasDerivAt (dfpart X) (hingeKernel X t) t := by
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt y) (1 / (2 * Real.sqrt t)) t :=
    Real.hasDerivAt_sqrt ht.ne'
  have hA := ((hd_id t).const_mul 2).mul h2
  have hB := h2.const_mul (2 * X)
  have hA0 : 2 * t * Real.sqrt t ≠ 0 := by positivity
  have hB0 : 2 * X * Real.sqrt t ≠ 0 := by positivity
  have h := (hA.inv hA0).neg.add (hB.inv hB0)
  refine h.congr_deriv ?_
  -- this Mathlib states `HasDerivAt.mul` with a pointwise product of functions;
  -- evaluate it so the √t inside becomes visible to the rewrite below
  try simp only [Pi.mul_apply]
  unfold hingeKernel
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ t = s ^ 2 :=
    ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, (Real.sq_sqrt ht.le).symm⟩
  rw [Real.sqrt_sq hs0.le]
  have hs' : s ≠ 0 := hs0.ne'
  have hX' : X ≠ 0 := hX.ne'
  first
    | (field_simp; ring)
    | (field_simp; done)
    | (simp only [div_eq_mul_inv, mul_inv]; field_simp; ring)

lemma hasDerivAt_Fint {X t : ℝ} (hX : 0 < X) (ht : 0 < t) :
    HasDerivAt (Fint X) (fpart X t) t := by
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt y) (1 / (2 * Real.sqrt t)) t :=
    Real.hasDerivAt_sqrt ht.ne'
  have h := ((h2.const_mul 2).sub ((hd_id t).mul_const (2 / Real.sqrt X))).add
    ((((hd_id t).mul h2).const_mul (2 / 3)).div_const X)
  refine h.congr_deriv ?_
  unfold fpart
  have hX' : X ≠ 0 := hX.ne'
  have hsX : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX).ne'
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ t = s ^ 2 :=
    ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, (Real.sq_sqrt ht.le).symm⟩
  rw [Real.sqrt_sq hs0.le]
  have hs' : s ≠ 0 := hs0.ne'
  first | (field_simp; ring) | field_simp

lemma continuousOn_hingeKernel {X : ℝ} (hX : 0 < X) :
    ContinuousOn (hingeKernel X) (Set.Ioi 0) := by
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  have h1 : 4 * t ^ 2 * Real.sqrt t ≠ 0 := by positivity
  have h2 : 4 * X * t * Real.sqrt t ≠ 0 := by positivity
  have hs : ContinuousAt Real.sqrt t := Real.continuous_sqrt.continuousAt
  have hA : ContinuousAt (fun y : ℝ ↦ 4 * y ^ 2 * Real.sqrt y) t :=
    ((continuous_const.mul (continuous_id.pow 2)).continuousAt).mul hs
  have hB : ContinuousAt (fun y : ℝ ↦ 4 * X * y * Real.sqrt y) t :=
    ((continuous_const.mul continuous_id).continuousAt).mul hs
  exact ((continuousAt_const.mul (hA.inv₀ h1)).sub (hB.inv₀ h2)).continuousWithinAt

/-- The antiderivative of K_X(t) (t − a): f_X'(t)(t − a) − f_X(t). -/
lemma hasDerivAt_hingeAnti {X t : ℝ} (hX : 0 < X) (ht : 0 < t) (a : ℝ) :
    HasDerivAt (fun y : ℝ ↦ dfpart X y * (y - a) - fpart X y) (hingeKernel X t * (t - a)) t := by
  have h := ((hasDerivAt_dfpart hX ht).mul (hd_sub t a)).sub (hasDerivAt_fpart hX ht)
  refine h.congr_deriv ?_
  ring

/-- **One hinge.** For 1 ≤ a ≤ X, ∫₁^X K_X(t) (t − a)⁺ dt = f_X(a). -/
lemma integral_hinge {X a : ℝ} (hX : 0 < X) (ha : 1 ≤ a) (haX : a ≤ X) :
    ∫ t in (1 : ℝ)..X, hingeKernel X t * max (t - a) 0 = fpart X a := by
  have ha0 : 0 < a := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ hingeKernel X t * max (t - a) 0) (Set.Ioi 0) :=
    (continuousOn_hingeKernel hX).mul
      ((continuous_id.sub continuous_const).max continuous_const).continuousOn
  have hint : ∀ u v : ℝ, 0 < u → 0 < v →
      IntervalIntegrable (fun t : ℝ ↦ hingeKernel X t * max (t - a) 0) volume u v :=
    fun u v hu hv ↦ (hcont.mono (hinge_uIcc_subset hu hv)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 1 a one_pos ha0)
    (hint a X ha0 hX)]
  have h1 : (∫ t in (1 : ℝ)..a, hingeKernel X t * max (t - a) 0)
      = ∫ t in (1 : ℝ)..a, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le ha] at ht
    try dsimp only
    rw [max_eq_right (show t - a ≤ 0 by linarith [ht.2]), mul_zero]
  have h2 : (∫ t in a..X, hingeKernel X t * max (t - a) 0)
      = ∫ t in a..X, hingeKernel X t * (t - a) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le haX] at ht
    try dsimp only
    rw [max_eq_left (show (0 : ℝ) ≤ t - a by linarith [ht.1])]
  have hG : ∀ t ∈ Set.uIcc a X,
      HasDerivAt (fun y : ℝ ↦ dfpart X y * (y - a) - fpart X y) (hingeKernel X t * (t - a)) t := by
    intro t ht
    rw [Set.uIcc_of_le haX] at ht
    exact hasDerivAt_hingeAnti hX (by linarith [ht.1]) a
  have hGi : IntervalIntegrable (fun t : ℝ ↦ hingeKernel X t * (t - a)) volume a X :=
    (((continuousOn_hingeKernel hX).mono (hinge_uIcc_subset ha0 hX)).mul
      (continuous_id.sub continuous_const).continuousOn).intervalIntegrable
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hGi
  rw [h1, h2, h3, intervalIntegral.integral_zero, zero_add]
  simp only [fpart_self hX, dfpart_self]
  ring

/-- The antiderivative of K_X(t) (t − 1)²/2. -/
lemma hasDerivAt_meanAnti {X t : ℝ} (hX : 0 < X) (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ dfpart X y * ((y - 1) ^ 2 / 2) - fpart X y * (y - 1) + Fint X y)
      (hingeKernel X t * ((t - 1) ^ 2 / 2)) t := by
  have hq := ((hd_sub t 1).mul (hd_sub t 1)).div_const 2
  have h := (((hasDerivAt_dfpart hX ht).mul hq).sub ((hasDerivAt_fpart hX ht).mul (hd_sub t 1))).add
    (hasDerivAt_Fint hX ht)
  convert h using 1 <;> (try funext y) <;>
    (try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]) <;> ring

/-- **The mean density.** ∫₁^X K_X(t) (t − 1)²/2 dt = ∫₁^X f_X = F(X) − F(1). -/
lemma integral_hinge_mean {X : ℝ} (hX : 1 ≤ X) :
    ∫ t in (1 : ℝ)..X, hingeKernel X t * ((t - 1) ^ 2 / 2) = Fint X X - Fint X 1 := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hH : ∀ t ∈ Set.uIcc (1 : ℝ) X,
      HasDerivAt (fun y : ℝ ↦ dfpart X y * ((y - 1) ^ 2 / 2) - fpart X y * (y - 1) + Fint X y)
        (hingeKernel X t * ((t - 1) ^ 2 / 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hX] at ht
    exact hasDerivAt_meanAnti hX0 (by linarith [ht.1])
  have hHi : IntervalIntegrable (fun t : ℝ ↦ hingeKernel X t * ((t - 1) ^ 2 / 2)) volume 1 X :=
    (((continuousOn_hingeKernel hX0).mono (hinge_uIcc_subset one_pos hX0)).mul
      (by fun_prop : Continuous fun t : ℝ ↦ (t - 1) ^ 2 / 2).continuousOn).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH hHi]
  simp only [fpart_self hX0, dfpart_self]
  ring

/-- **Closed form of the compensator at σ = 1/2.** -/
lemma compensator_half (R : ℝ) :
    compensator (1 / 2) R
      = 2 / 3 * Real.exp (R / 2) - 2 + 2 * Real.exp (-(R / 2)) - 2 / 3 * Real.exp (-R) := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun y : ℝ ↦ 2 * Real.exp (y / 2) - 2 * Real.exp (y - R / 2)
          + 2 / 3 * Real.exp (3 / 2 * y - R))
        (Real.exp (x / 2) * trialKernel (1 / 2) (R - x)) x := by
    intro x _
    have h1 := ((hd_id x).div_const 2).exp
    have h2 := ((hd_id x).sub_const (R / 2)).exp
    have h3 := (((hd_id x).const_mul (3 / 2)).sub_const R).exp
    have h := ((h1.const_mul 2).sub (h2.const_mul 2)).add (h3.const_mul (2 / 3))
    refine h.congr_deriv ?_
    have e2 : Real.exp (x - R / 2) = Real.exp (x / 2) * Real.exp (-(1 / 2) * (R - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (3 / 2 * x - R)
        = Real.exp (x / 2) * Real.exp (-(1 / 2) * (R - x)) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e2, e3]
    unfold trialKernel
    ring
  have hc : Continuous (fun x : ℝ ↦ Real.exp (x / 2) * trialKernel (1 / 2) (R - x)) := by
    unfold trialKernel
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 R)
  unfold compensator
  rw [h]
  have a1 : Real.exp (R - R / 2) = Real.exp (R / 2) := by congr 1; ring
  have a2 : Real.exp (3 / 2 * R - R) = Real.exp (R / 2) := by congr 1; ring
  have a4 : Real.exp (0 - R / 2) = Real.exp (-(R / 2)) := by congr 1; ring
  have a5 : Real.exp (3 / 2 * 0 - R) = Real.exp (-R) := by congr 1; ring
  simp only [a1, a2, a4, a5, zero_div, Real.exp_zero]
  ring

lemma compensator_half_log {X : ℝ} (hX : 0 < X) :
    compensator (1 / 2) (Real.log X) = Fint X X - Fint X 1 := by
  rw [compensator_half]
  have e1 : Real.exp (Real.log X / 2) = Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX]; congr 1; ring
  have e2 : Real.exp (-(Real.log X / 2)) = (Real.sqrt X)⁻¹ := by
    rw [Real.exp_neg, e1]
  have e3 : Real.exp (-Real.log X) = X⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hX]
  rw [e1, e2, e3]
  unfold Fint
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ X = s ^ 2 :=
    ⟨Real.sqrt X, Real.sqrt_pos.mpr hX, (Real.sq_sqrt hX.le).symm⟩
  rw [Real.sqrt_sq hs.le, Real.sqrt_one]
  have hs' : s ≠ 0 := hs.ne'
  first | (field_simp; ring) | field_simp

private lemma hinge_key {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (L : ℝ) :
    L / a * (1 - a / b) ^ 2 = L * (a⁻¹ - 2 / b + a / b ^ 2) := by
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  first | (field_simp; ring) | field_simp

/-- **One weighted spike at σ = 1/2.** For 1 ≤ n ≤ X it equals c(n) Λ(n) f_X(n). -/
lemma wspike_half_eq (c : ℕ → ℝ) {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 0 < n) (hnX : (n : ℝ) ≤ X) :
    wspike (1 / 2) c n (Real.log X) = c n * Λ n * fpart X n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hval : (Λ n : ℝ) / Real.sqrt n * trialKernel (1 / 2) (Real.log X - Real.log n)
      = Λ n * fpart X n := by
    have e : Real.exp (-(1 / 2) * (Real.log X - Real.log n)) = Real.sqrt n / Real.sqrt X := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0,
        Real.rpow_def_of_pos hX, ← Real.exp_sub]
      congr 1; ring
    rw [trialKernel, e, hinge_key (Real.sqrt_pos.mpr hn0) (Real.sqrt_pos.mpr hX),
      Real.sq_sqrt hX.le, fpart]
  unfold wspike spike
  rw [Set.indicator_apply]
  split_ifs with h
  · rw [hval]; ring
  · have hle : Real.log X ≤ Real.log n := by
      first | exact not_lt.mp h | simpa using h
    have hXn : X ≤ n := (Real.log_le_log_iff hX hn0).mp hle
    have heq : (n : ℝ) = X := le_antisymm hnX hXn
    rw [heq, fpart_self hX]; ring

lemma hingeA_eq (c : ℕ → ℝ) {X t : ℝ} (ht : 0 ≤ t) (htX : t ≤ X) :
    hingeA c t
      = (∑ n ∈ Finset.range (⌊X⌋₊ + 1), c n * Λ n * max (t - (n : ℝ)) 0) - (t - 1) ^ 2 / 2 := by
  unfold hingeA
  congr 1
  have hsub : Finset.range (⌊t⌋₊ + 1) ⊆ Finset.range (⌊X⌋₊ + 1) :=
    Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono htX) 1)
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_range] at hn
    have hnt : (n : ℝ) ≤ t := (Nat.le_floor_iff ht).mp (by omega)
    rw [max_eq_left (show (0 : ℝ) ≤ t - (n : ℝ) by linarith)]
  · intro n _ hn
    rw [Finset.mem_range, not_lt] at hn
    have hlt : t < n := Nat.lt_of_floor_lt (by omega)
    rw [max_eq_right (show t - (n : ℝ) ≤ 0 by linarith), mul_zero]

/-- **Hinge transfer at σ = 1/2.** For every weight c and X ≥ 1,

  P_{1/2,c}(log X) = ∫₁^X K_X(t) A_c(t) dt,

with K_X(t) = 3/(4t²√t) − 1/(4Xt√t) ≥ 0 on [1, X] and
A_c(t) = Σ_{n ≤ t} c(n)Λ(n)(t − n) − (t − 1)²/2. -/
theorem twistedEnergy_half_eq_hinge (c : ℕ → ℝ) {X : ℝ} (hX : 1 ≤ X) :
    twistedEnergy (1 / 2) c (Real.log X)
      = ∫ t in (1 : ℝ)..X, hingeKernel X t * hingeA c t := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hsub := hinge_uIcc_subset one_pos hX0
  have hcont : ∀ n : ℕ, ContinuousOn
      (fun t : ℝ ↦ c n * Λ n * (hingeKernel X t * max (t - (n : ℝ)) 0)) (Set.uIcc 1 X) :=
    fun n ↦ continuousOn_const.mul (((continuousOn_hingeKernel hX0).mono hsub).mul
      ((continuous_id.sub continuous_const).max continuous_const).continuousOn)
  have hintM : IntervalIntegrable (fun t : ℝ ↦ hingeKernel X t * ((t - 1) ^ 2 / 2)) volume 1 X :=
    (((continuousOn_hingeKernel hX0).mono hsub).mul
      (by fun_prop : Continuous fun t : ℝ ↦ (t - 1) ^ 2 / 2).continuousOn).intervalIntegrable
  have hintS : IntervalIntegrable (fun t : ℝ ↦ ∑ n ∈ Finset.range (⌊X⌋₊ + 1),
      c n * Λ n * (hingeKernel X t * max (t - (n : ℝ)) 0)) volume 1 X :=
    (continuousOn_finsetSum _ (fun n _ ↦ hcont n)).intervalIntegrable
  have hintN : ∀ n ∈ Finset.range (⌊X⌋₊ + 1), IntervalIntegrable
      (fun t : ℝ ↦ c n * Λ n * (hingeKernel X t * max (t - (n : ℝ)) 0)) volume 1 X :=
    fun n _ ↦ (hcont n).intervalIntegrable
  have hcongr : (∫ t in (1 : ℝ)..X, hingeKernel X t * hingeA c t)
      = ∫ t in (1 : ℝ)..X, ((∑ n ∈ Finset.range (⌊X⌋₊ + 1),
          c n * Λ n * (hingeKernel X t * max (t - (n : ℝ)) 0))
          - hingeKernel X t * ((t - 1) ^ 2 / 2)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hX] at ht
    try dsimp only
    rw [hingeA_eq c (by linarith [ht.1]) ht.2, mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hcongr, intervalIntegral.integral_sub hintS hintM,
    intervalIntegral.integral_finsetSum hintN,
    integral_hinge_mean hX, twistedEnergy, weightedPrimePart,
    (hasSum_wspike (1 / 2) c (Real.log X)).tsum_eq, Real.exp_log hX0, compensator_half_log hX0]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [intervalIntegral.integral_const_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [wspike, spike]
  · have hnX : (n : ℝ) ≤ X := by
      rw [Finset.mem_range] at hn
      exact (Nat.le_floor_iff hX0.le).mp (by omega)
    have hn1 : (1 : ℝ) ≤ n := by
      first | exact_mod_cast hpos | exact_mod_cast Nat.one_le_iff_ne_zero.mpr hpos.ne'
    rw [wspike_half_eq c hX0 hpos hnX, integral_hinge hX0 hn1 hnX]

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.integral_hinge
#print axioms RHFormalization.TrialEnergy.integral_hinge_mean
#print axioms RHFormalization.TrialEnergy.compensator_half
#print axioms RHFormalization.TrialEnergy.twistedEnergy_half_eq_hinge
