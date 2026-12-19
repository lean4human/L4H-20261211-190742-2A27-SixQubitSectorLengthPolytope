import SectorSpinFlip
import EuclideanBridge
import MidpointAssembly
import SitePauli
import WordSupport

open Matrix
open scoped InnerProductSpace

namespace ShadowQuantum

private theorem oneSiteWord_eq (i : Fin 6) (a : Fin 3) : SitePauli.oneSiteWord i a = TwoA27.oneWord i a := by
  funext j
  simp [SitePauli.oneSiteWord, TwoA27.oneWord, Pi.single_apply]

private theorem pauli_moment_norm (ψ : Config 6 → ℂ) (w : Fin 6 → Fin 4) :
    ‖expectation ψ (pauliWord w)‖^2 = ((expectation ψ (pauliWord w)).re)^2 := by
  have hh : (expectation ψ (pauliWord w)).im = 0 := by
    rw [expectation_as_dot]
    exact (pauliWord_hermitian w).im_star_dotProduct_mulVec_self _
  rw [Complex.sq_norm, Complex.normSq_apply, hh]
  ring

private theorem W_spinFlip_skew (i : Fin 6) (a : Fin 3) :
    (SitePauli.W i a * fullSpinFlip 6)ᵀ = -(SitePauli.W i a * fullSpinFlip 6) := by
  simpa [SitePauli.B, Pi.single_apply] using SitePauli.B_spinFlip_skew i (Pi.single a 1)

private theorem sitePair_sum (f : Fin 6 → Fin 6 → ℝ) :
    (∑ ij : SitePair, f ij.1.1 ij.1.2) =
      ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => i < j), f i j := by
  calc
    _ = ∑ ij ∈ (Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun ij => ij.1 < ij.2),
        f ij.1 ij.2 :=
      (Finset.sum_subtype (p := fun ij : Fin 6 × Fin 6 => ij.1 < ij.2) _ (by simp)
        (fun ij => f ij.1 ij.2)).symm
    _ = _ := by simp [Finset.sum_filter, Fintype.sum_prod_type]

theorem no_midpoint (ψ : Config 6 → ℂ) (hψ : (∑ x, ‖ψ x‖^2) = 1)
    (h₁ : sectorLength ψ 1 = 3) (h₂ : sectorLength ψ 2 = 12)
    (h₃ : sectorLength ψ 3 = 10) : False := by
  let ψe := euclid ψ
  let φ := timeReverse ψ
  let φe := euclid φ
  let x (i : Fin 6) (a : Fin 3) := euclid (SitePauli.W i a *ᵥ ψ)
  let p (i : Fin 6) (a : Fin 3) := (expectation ψ (SitePauli.W i a)).re
  have hW (i : Fin 6) (a : Fin 3) : (SitePauli.W i a).IsHermitian := pauliWord_hermitian _
  have heψ : ‖ψe‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (zero_le_one : (0:ℝ) ≤ 1), euclid_norm_sq, hψ, one_pow]
  have heφ : ‖φe‖ = 1 := timeReverse_norm_aux (spinFlip_adjoint_mul 6) ψ heψ
  have hflip : ‖⟪φe, ψe⟫_ℂ‖^2 = 1/2 := by
    have hs := third_sector_spinFlip ψ hψ
    rw [h₁, h₃] at hs
    have hh : ‖⟪φe, ψe⟫_ℂ‖^2 = Complex.normSq (star ψ ⬝ᵥ timeReverse ψ) := by
      rw [Complex.sq_norm, ← euclid_inner, ← inner_conj_symm φe ψe,
        Complex.normSq_conj]
    rw [hh]
    linarith only [hs]
  have hxψ (i : Fin 6) (a : Fin 3) : (⟪x i a, ψe⟫_ℂ).re = p i a := by
    simp only [x, p, ψe, euclid_inner, expectation_as_dot]
    exact congrArg Complex.re (move_hermitian (pauliWord_hermitian _) ψ ψ)
  have hxφ (i : Fin 6) (a : Fin 3) : ⟪x i a, φe⟫_ℂ = 0 := by
    simp only [x, φe, φ, euclid_inner, timeReverse]
    rw [move_hermitian (hW i a), Matrix.mulVec_mulVec]
    exact skew_dot_zero (W_spinFlip_skew i a) _
  have hxnorm (i : Fin 6) : ‖∑ a, (p i a : ℂ) • x i a‖ ^ 2 = ∑ a, p i a ^ 2 := by
    have hx : (∑ a, (p i a : ℂ) • x i a) = euclid (SitePauli.B i (p i) *ᵥ ψ) := by
      rw [SitePauli.B, Matrix.sum_mulVec]
      simp only [Matrix.smul_mulVec, euclid_sum, x]
    rw [hx]
    exact square_norm_action (SitePauli.B_hermitian _ _) _ (SitePauli.B_sq _ _) ψ heψ
  have hfirst : (∑ i, ∑ a, p i a ^ 2) = 3 := by
    change (∑ w ∈ Finset.univ.filter (fun w => TwoA27.wordWeight w = 1),
        ‖expectation ψ (pauliWord w)‖^2) = 3 at h₁
    rw [TwoA27.sum_weight_one] at h₁
    simpa only [p, SitePauli.W, oneSiteWord_eq, pauli_moment_norm] using h₁
  have hpair (ij : SitePair) (ab : Fin 3 × Fin 3) :
      (⟪x ij.1.1 ab.1, x ij.1.2 ab.2⟫_ℂ).re ^ 2 =
      ‖expectation ψ (pauliWord (TwoA27.twoWord ij.1.1 ij.1.2 ab.1 ab.2))‖^2 := by
    simp only [x, euclid_inner]
    rw [move_hermitian (hW ij.1.1 ab.1),
      Matrix.mulVec_mulVec, SitePauli.W_mul_W ij.2.ne, pauli_moment_norm, expectation_as_dot]
    rfl
  have hsecond : (∑ ij : SitePair, ∑ ab : Fin 3 × Fin 3,
      (⟪x ij.1.1 ab.1, x ij.1.2 ab.2⟫_ℂ).re ^ 2) ≤ 12 := by
    change (∑ w ∈ Finset.univ.filter (fun w => TwoA27.wordWeight w = 2),
        ‖expectation ψ (pauliWord w)‖^2) = 12 at h₂
    rw [TwoA27.sum_weight_two] at h₂
    simp_rw [hpair, Fintype.sum_prod_type]
    rw [sitePair_sum (fun i j => ∑ a : Fin 3, ∑ b : Fin 3,
      ‖expectation ψ (pauliWord (TwoA27.twoWord i j a b))‖^2), h₂]
  exact midpoint_impossible_core ψe φe heψ heφ p x hfirst hsecond hflip hxψ hxφ hxnorm

end ShadowQuantum
