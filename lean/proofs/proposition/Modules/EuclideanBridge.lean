import Mathlib

open Matrix
open scoped InnerProductSpace

namespace ShadowQuantum

abbrev euclid {ι : Type*} (v : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 v

theorem euclid_inner {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    ⟪euclid x, euclid y⟫_ℂ = star x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

theorem euclid_norm_sq {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    ‖euclid x‖^2 = ∑ i, ‖x i‖^2 := EuclideanSpace.norm_sq_eq _

theorem euclid_sum {ι κ : Type*} [Fintype κ] (x : κ → ι → ℂ) (t : κ → ℝ) :
    euclid (∑ j, (t j : ℂ) • x j) = ∑ j, (t j : ℂ) • euclid (x j) := by
  apply WithLp.ofLp_injective
  simp

theorem move_hermitian {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x y : ι → ℂ) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (A *ᵥ y) := by
  rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]

theorem skew_dot_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} (hA : Aᵀ = -A)
    (x : ι → ℂ) : x ⬝ᵥ (A *ᵥ x) = 0 := by
  have hx : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) :=
    Matrix.dotProduct_transpose_mulVec _ _ _
  rw [hA, Matrix.neg_mulVec, dotProduct_neg] at hx
  exact self_eq_neg.mp hx.symm

theorem square_norm_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (r : ℝ) (hAsq : A * A = (r : ℂ) • 1)
    (x : ι → ℂ) (hx : ‖euclid x‖ = 1) : ‖euclid (A *ᵥ x)‖ ^ 2 = r := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), euclid_inner, move_hermitian hA, Matrix.mulVec_mulVec,
    hAsq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, ← euclid_inner,
    inner_self_eq_norm_sq_to_K, hx]
  simp

theorem timeReverse_norm_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Matrix ι ι ℂ} (hJ : Jᴴ * J = 1) (x : ι → ℂ) (hx : ‖euclid x‖ = 1) :
    ‖euclid (J *ᵥ star x)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (zero_le_one : (0:ℝ) ≤ 1)]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), euclid_inner, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec, dotProduct_comm,
    star_star, ← euclid_inner, inner_self_eq_norm_sq (𝕜 := ℂ), hx]

end ShadowQuantum
