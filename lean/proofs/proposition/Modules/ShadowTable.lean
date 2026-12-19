import Mathlib

open Finset Polynomial

namespace TwoA27

/-- Six local swap sectors contribute factors 1 + X and 1 - 3X. -/
noncomputable def shadowPolynomial (k : ℕ) : ℝ[X] :=
  (1 + X) ^ (6-k) * (1 + C (-3 : ℝ) * X) ^ k

noncomputable def shadowCoefficient (m k : ℕ) : ℝ :=
  (shadowPolynomial k).coeff m

private theorem coeff_linear_pow (r : ℝ) (n m : ℕ) :
    ((1 + C r * X) ^ n).coeff m = r ^ m * (n.choose m : ℝ) := by
  rw [add_comm, add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, one_pow, mul_one, mul_pow, ← map_pow, ← C_eq_natCast,
    coeff_mul_C, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · intro hm
    have h : n < m := by
      simp only [mem_range, not_lt] at hm
      omega
    simp [Nat.choose_eq_zero_of_lt h]

theorem shadowCoefficient_binomial (m k : ℕ) :
    shadowCoefficient m k =
      ∑ j ∈ Finset.range (m+1),
        ((6-k).choose (m-j) : ℝ) * (k.choose j : ℝ) * (-3 : ℝ)^j := by
  unfold shadowCoefficient shadowPolynomial
  rw [mul_comm]
  rw [coeff_mul, Nat.antidiagonal_eq_map, Finset.sum_map]
  simp only [Polynomial.coeff_one_add_X_pow, coeff_linear_pow]
  apply Finset.sum_congr rfl
  intro j _
  change (-3 : ℝ)^j * (k.choose j : ℝ) * ((6-k).choose (m-j) : ℝ) = _
  ring

end TwoA27
