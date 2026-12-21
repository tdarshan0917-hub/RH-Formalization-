import Mathlib

/-!
# Engine brick E4: frame orthogonality

The tight frame of N-th roots of unity pairs place `a` only with place `b` when `a + b ≡ 0 mod N`:

  ∑_{j<N} (ζ^a)^j (ζ^b)^j = N · [N ∣ a + b].

This is the identity that makes Frobenius couplings of the frame theta product land only on
partner places (numerically: every nonzero jet on moving places keeps full divisibility, while
a place paired with its own partner loses it on mixed jets).
-/

open Finset

namespace RHFormalization.TrialEnergy

/-- Orthogonality of powers of a primitive N-th root of unity. -/
theorem frame_orthogonality {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (m : ℕ) :
    ∑ j ∈ range N, (ζ ^ m) ^ j = if N ∣ m then (N : ℂ) else 0 := by
  by_cases h : N ∣ m
  · rw [if_pos h]
    have h1 : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).mpr h
    simp [h1]
  · rw [if_neg h]
    have h1 : ζ ^ m ≠ 1 := fun e => h ((hζ.pow_eq_one_iff_dvd m).mp e)
    have hN : (ζ ^ m) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hg := geom_sum_mul (ζ ^ m) N
    rw [hN, sub_self] at hg
    rcases mul_eq_zero.mp hg with h2 | h2
    · exact h2
    · exact absurd (sub_eq_zero.mp h2) h1

/-- Frame pairing: place `a` couples to place `b` exactly when `a + b ≡ 0 mod N`. -/
theorem frame_pairing {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (a b : ℕ) :
    ∑ j ∈ range N, (ζ ^ a) ^ j * (ζ ^ b) ^ j = if N ∣ a + b then (N : ℂ) else 0 := by
  rw [← frame_orthogonality hζ (a + b)]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add, mul_pow]

end RHFormalization.TrialEnergy

#print axioms RHFormalization.TrialEnergy.frame_orthogonality
#print axioms RHFormalization.TrialEnergy.frame_pairing
