import RHFormalization.TrialEnergy.TrialKernel

/-!
# Trial energy, piece 2d-i: the prime sum as a sum of spikes

The prime part of P_σ(R) is a finite sum over n ≤ e^R. Here it is rewritten as an infinite sum
of "spikes", one per n, each switched on once R passes log n:

  spike_σ(n, R) = 1_{R > log n} · Λ(n) n^{−1/2} k_σ(R − log n).

At R = log n the window is k_σ(0) = 0, so a strict or non-strict switch gives the same value.
-/

open Set ArithmeticFunction

namespace RHFormalization.TrialEnergy

/-- The contribution of n to the prime part of P_σ(R). -/
noncomputable def spike (σ : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  (Ioi (Real.log n)).indicator
    (fun R ↦ (Λ n : ℝ) / Real.sqrt n * trialKernel σ (R - Real.log n)) R

/-- **The prime part of P_σ(R) is the sum of all spikes.** -/
lemma primePart_eq_tsum_spike (σ R : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊,
        (Λ n : ℝ) / Real.sqrt n * trialKernel σ (R - Real.log n))
      = ∑' n, spike σ n R := by
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp R⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hle : (n : ℝ) ≤ Real.exp R := (Nat.le_floor_iff (Real.exp_pos R).le).mp hn.2
    have hlog : Real.log n ≤ R := by
      rw [Real.log_le_iff_le_exp (by linarith)]; exact hle
    simp only [spike]
    rw [Set.indicator_apply]
    rcases hlog.lt_or_eq with hlt | heq
    · rw [if_pos (by simpa using hlt)]
    · rw [if_neg (by rw [heq]; simp), heq, sub_self]
      simp [trialKernel]
  · intro n hn
    simp only [spike]
    rw [Set.indicator_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have hfl : ⌊Real.exp R⌋₊ < n := by
        by_contra h
        push_neg at h
        exact hn (Finset.mem_Icc.mpr ⟨hpos, h⟩)
      have hgt : Real.exp R < n := Nat.lt_of_floor_lt hfl
      have hlog : R < Real.log n := (Real.lt_log_iff_exp_lt (by positivity)).mpr hgt
      rw [if_neg (by simp only [mem_Ioi, not_lt]; exact hlog.le)]

/-- **P_σ(R) in spike form.** -/
lemma trialEnergy_eq_tsum_spike (σ R : ℝ) :
    trialEnergy σ R = (∑' n, spike σ n R)
      - ∫ x in (0 : ℝ)..R, Real.exp (x / 2) * trialKernel σ (R - x) := by
  rw [trialEnergy, primePart_eq_tsum_spike]

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.primePart_eq_tsum_spike
#print axioms RHFormalization.TrialEnergy.trialEnergy_eq_tsum_spike
