import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators InnerProductSpace

theorem SixQubitMidpoint.residual_specs
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (psi phi : E) (hpsi : ‖psi‖ = 1) (hphi : ‖phi‖ = 1) :
    let residual := psi - ⟪phi, psi⟫_ℂ • phi
    ⟪phi, residual⟫_ℂ = 0 ∧ ‖residual‖ ^ 2 = 1 - ‖⟪phi, psi⟫_ℂ‖ ^ 2 := by
  dsimp only
  let g := ⟪phi, psi⟫_ℂ
  have hself : ⟪phi, phi⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hphi]
    norm_num
  have horth : ⟪phi, psi - g • phi⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, hself, mul_one]
    exact sub_self g
  refine ⟨horth, ?_⟩
  have hscaled : ⟪g • phi, psi - g • phi⟫_ℂ = 0 := by
    rw [inner_smul_left, horth, mul_zero]
  have hsum : g • phi + (psi - g • phi) = psi := add_sub_cancel _ _
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hscaled
  rw [hsum, norm_smul, hphi, mul_one, hpsi] at hpyth
  change ‖psi - g • phi‖ ^ 2 = 1 - ‖g‖ ^ 2
  nlinarith only [hpyth]

theorem SixQubitMidpoint.residual_pairing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (psi phi v : E) (horth : ⟪v, phi⟫_ℂ = 0) :
    ⟪v, psi - ⟪phi, psi⟫_ℂ • phi⟫_ℂ = ⟪v, psi⟫_ℂ := by
  rw [inner_sub_right, inner_smul_right, horth, mul_zero, sub_zero]

theorem SixQubitMidpoint.residual_deficit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (residual v : E) (t : ℝ) (hnorm : ‖v‖ ^ 2 = t)
    (hinner : (⟪v, residual⟫_ℂ).re = t) :
    ‖v - residual‖ ^ 2 = ‖residual‖ ^ 2 - t := by
  rw [@norm_sub_sq ℂ, hnorm]
  change t - 2 * (⟪v, residual⟫_ℂ).re + ‖residual‖ ^ 2 = ‖residual‖ ^ 2 - t
  rw [hinner]
  ring

theorem SixQubitMidpoint.eq_residual_of_sum
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (residual : E) (v : ι → E) (t : ι → ℝ)
    (hnorm : ∀ i, ‖v i‖ ^ 2 = t i)
    (hinner : ∀ i, (⟪v i, residual⟫_ℂ).re = t i)
    (htotal : ∑ i, t i = (Fintype.card ι : ℝ) * ‖residual‖ ^ 2) :
    ∀ i, v i = residual := by
  have hdist (i : ι) : ‖v i - residual‖ ^ 2 = ‖residual‖ ^ 2 - t i :=
    SixQubitMidpoint.residual_deficit residual (v i) (t i) (hnorm i) (hinner i)
  have hzero : ∑ i, ‖v i - residual‖ ^ 2 = 0 := by
    simp_rw [hdist]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, htotal, sub_self]
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j - residual‖)).mp
    hzero i (Finset.mem_univ i)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))

theorem SixQubitMidpoint.re_inner_weighted
    {α β E : Type*} [Fintype α] [Fintype β] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p : α → ℝ) (q : β → ℝ) (x : α → E) (y : β → E) :
    (⟪∑ a, (p a : ℂ) • x a, ∑ b, (q b : ℂ) • y b⟫_ℂ).re =
      ∑ ab : α × β, p ab.1 * q ab.2 * (⟪x ab.1, y ab.2⟫_ℂ).re := by
  have hexpand :
      ⟪∑ a, (p a : ℂ) • x a, ∑ b, (q b : ℂ) • y b⟫_ℂ =
        ∑ a, ∑ b, ((p a * q b : ℝ) : ℂ) * ⟪x a, y b⟫_ℂ := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro a _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hexpand, Fintype.sum_prod_type]
  change RCLike.reLm (K := ℂ) (∑ a, ∑ b, ((p a * q b : ℝ) : ℂ) * ⟪x a, y b⟫_ℂ) = _
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (((p a * q b : ℝ) : ℂ) * ⟪x a, y b⟫_ℂ).re =
    p a * q b * (⟪x a, y b⟫_ℂ).re
  simp [Complex.mul_re]

theorem SixQubitMidpoint.pair_sum_sq_ge_one
    {α β E : Type*} [Fintype α] [Fintype β] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p : α → ℝ) (q : β → ℝ) (x : α → E) (y : β → E) (residual : E)
    (hpos : 0 < ‖residual‖ ^ 2)
    (hp : ∑ a, p a ^ 2 = ‖residual‖ ^ 2)
    (hq : ∑ b, q b ^ 2 = ‖residual‖ ^ 2)
    (hx : ∑ a, (p a : ℂ) • x a = residual)
    (hy : ∑ b, (q b : ℂ) • y b = residual) :
    1 ≤ ∑ ab : α × β, (⟪x ab.1, y ab.2⟫_ℂ).re ^ 2 := by
  let weights := fun ab : α × β => p ab.1 * q ab.2
  let correl := fun ab : α × β => (⟪x ab.1, y ab.2⟫_ℂ).re
  have hsum : ∑ ab, weights ab * correl ab = ‖residual‖ ^ 2 := by
    have h := SixQubitMidpoint.re_inner_weighted p q x y
    rw [hx, hy] at h
    rw [← h]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) residual
  have hweights : ∑ ab, weights ab ^ 2 = (‖residual‖ ^ 2) * (‖residual‖ ^ 2) := by
    simp_rw [weights, mul_pow]
    rw [Fintype.sum_prod_type]
    change (∑ a, ∑ b, p a ^ 2 * q b ^ 2) = _
    rw [← Fintype.sum_mul_sum (fun a => p a ^ 2) (fun b => q b ^ 2), hp, hq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ weights correl
  rw [hsum, hweights, pow_two (‖residual‖ ^ 2)] at hcs
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hcs) (mul_pos hpos hpos)
