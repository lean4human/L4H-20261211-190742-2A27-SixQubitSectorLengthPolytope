import HilbertCompression

open scoped BigOperators InnerProductSpace

namespace ShadowQuantum

abbrev SitePair := {ij : Fin 6 × Fin 6 // ij.1 < ij.2}

private theorem sitePair_card : Fintype.card SitePair = 15 := by decide

theorem midpoint_impossible_core
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ φ : E) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (p : Fin 6 → Fin 3 → ℝ) (x : Fin 6 → Fin 3 → E)
    (h₁ : ∑ i, ∑ a, p i a ^ 2 = 3)
    (h₂ : ∑ ij : SitePair, ∑ ab : Fin 3 × Fin 3,
      (⟪x ij.1.1 ab.1, x ij.1.2 ab.2⟫_ℂ).re ^ 2 ≤ 12)
    (hflip : ‖⟪φ, ψ⟫_ℂ‖ ^ 2 = 1/2)
    (hxψ : ∀ i a, (⟪x i a, ψ⟫_ℂ).re = p i a)
    (hxφ : ∀ i a, ⟪x i a, φ⟫_ℂ = 0)
    (hxnorm : ∀ i, ‖∑ a, (p i a : ℂ) • x i a‖ ^ 2 = ∑ a, p i a ^ 2) : False := by
  let residual := ψ - ⟪φ, ψ⟫_ℂ • φ
  let Bψ := fun i => ∑ a, (p i a : ℂ) • x i a
  let t := fun i => ∑ a, p i a ^ 2
  have hn : ‖residual‖ ^ 2 = 1/2 := by
    have hn' := (SixQubitMidpoint.residual_specs ψ φ hψ hφ).2
    change ‖residual‖ ^ 2 = 1 - ‖⟪φ, ψ⟫_ℂ‖ ^ 2 at hn'
    rw [hflip] at hn'
    linarith
  have hi (i : Fin 6) : (⟪Bψ i, residual⟫_ℂ).re = t i := by
    have he (a : Fin 3) :
        ⟪x i a, residual⟫_ℂ = ⟪x i a, ψ⟫_ℂ :=
      SixQubitMidpoint.residual_pairing ψ φ (x i a) (hxφ i a)
    simp only [Bψ, sum_inner, inner_smul_left, Complex.conj_ofReal, he]
    change RCLike.reLm (K := ℂ) (∑ a, (p i a : ℂ) * ⟪x i a, ψ⟫_ℂ) = t i
    simp only [map_sum]
    unfold t
    apply Finset.sum_congr rfl
    intro a ha
    change (((p i a : ℝ) : ℂ) * ⟪x i a, ψ⟫_ℂ).re = p i a ^ 2
    simp [Complex.mul_re, hxψ, pow_two]
  have ht : ∑ i, t i = (Fintype.card (Fin 6) : ℝ) * ‖residual‖ ^ 2 := by
    rw [h₁, Fintype.card_fin, hn]
    norm_num
  have hsame := SixQubitMidpoint.eq_residual_of_sum residual Bψ t hxnorm hi ht
  have ht' (i : Fin 6) : ∑ a, p i a ^ 2 = ‖residual‖ ^ 2 := by
    have h := hxnorm i
    change ‖Bψ i‖ ^ 2 = _ at h
    rwa [hsame i, eq_comm] at h
  have hpos : 0 < ‖residual‖ ^ 2 := by rw [hn]; norm_num
  have hp (ij : SitePair) : (1 : ℝ) ≤ ∑ ab : Fin 3 × Fin 3,
      (⟪x ij.1.1 ab.1, x ij.1.2 ab.2⟫_ℂ).re ^ 2 :=
    SixQubitMidpoint.pair_sum_sq_ge_one (p ij.1.1) (p ij.1.2) (x ij.1.1) (x ij.1.2) residual
      hpos (ht' _) (ht' _) (hsame _) (hsame _)
  have hsum := Finset.sum_le_sum (fun ij (_ : ij ∈ (Finset.univ : Finset SitePair)) => hp ij)
  have hc : (15 : ℝ) ≤ 12 := by
    simp [sitePair_card] at hsum
    exact hsum.trans h₂
  norm_num at hc

end ShadowQuantum
