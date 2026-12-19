import Pattern
import SpinFlip
import ShadowGenerating

open Matrix Polynomial
open scoped ComplexOrder

namespace ShadowQuantum

private theorem local_polynomial (a b : SpinPair) :
    (∑ l : Fin 4, X ^ (if l = 0 then 0 else 1) * C (localPauli l a b)) =
      (1 + X) * C (localProjector false a b) +
        (1 + C (-3 : ℂ) * X) * C (localProjector true a b) := by
  have hsum := congrArg (fun A : LocalOperator => A a b) localPauli_sum
  have hpos := congrArg (fun A : LocalOperator => A a b) localProjector_sum
  have hdiff := congrArg (fun A : LocalOperator => A a b) localProjector_difference
  change (∑ l : Fin 3, localPauli l.succ a b) = ((2 : ℂ) • localSwap - 1 : LocalOperator) a b at hsum
  change localProjector false a b + localProjector true a b = (1 : LocalOperator) a b at hpos
  change localProjector false a b - (3 : ℂ) * localProjector true a b =
    ((2 : ℕ) • localSwap - 1 : LocalOperator) a b at hdiff
  rw [two_smul] at hsum
  rw [two_nsmul] at hdiff
  have hSumEq := hsum.trans hdiff.symm
  rw [Fin.sum_univ_succ]
  simp only [localPauli_zero, ite_true, pow_zero, one_mul,
    ite_eq_right (Fin.succ_ne_zero _), pow_one,
    ← Finset.mul_sum, ← map_sum]
  rw [hSumEq, ← hpos, map_add, map_sub, map_mul, map_neg]
  ring

theorem sector_operator_eq (m : ℕ) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin 6 → Fin 4 => TwoA27.pauliWeight w = m),
      tensor (fun i => localPauli (w i))) =
    ∑ b : Fin 6 → Bool, (TwoA27.shadowCoefficient m (TwoA27.swapWeight b) : ℂ) • swapPattern b := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  change (∑ w ∈ Finset.univ.filter (fun w : Fin 6 → Fin 4 => TwoA27.pauliWeight w = m),
      ∏ i, localPauli (w i) (a i) (b i)) =
    ∑ s : Fin 6 → Bool, (TwoA27.shadowCoefficient m (TwoA27.swapWeight s) : ℂ) *
      ∏ i, localProjector (s i) (a i) (b i)
  rw [← TwoA27.pauli_product_coeff (fun i l => localPauli l (a i) (b i)),
    ← TwoA27.swap_product_coeff (fun i s => localProjector s (a i) (b i))]
  simp_rw [local_polynomial]

theorem pauliWord_hermitian {n : ℕ} (w : Fin n → Fin 4) : (pauliWord w).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  change star (∏ i, pauliEntry (w i) (b i) (a i)) = ∏ i, pauliEntry (w i) (a i) (b i)
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro i hi
  generalize w i = k
  generalize a i = x
  generalize b i = y
  fin_cases k <;> fin_cases x <;> fin_cases y <;> norm_num [pauliEntry]

private theorem expectation_square_re_of_hermitian {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (ψ : ι → ℂ) :
    ((expectation ψ A)^2).re = ‖expectation ψ A‖^2 := by
  have him : (expectation ψ A).im = 0 := by
    rw [expectation_as_dot]
    exact hA.im_star_dotProduct_mulVec_self ψ
  rw [Complex.sq_norm, pow_two, Complex.mul_re, Complex.normSq_apply, him]
  ring

noncomputable def sectorLength (ψ : Config 6 → ℂ) (m : ℕ) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin 6 → Fin 4 => TwoA27.pauliWeight w = m),
    ‖expectation ψ (pauliWord w)‖^2

private theorem expectation_sum {ι κ : Type*} [Fintype ι] (v : ι → ℂ)
    (s : Finset κ) (A : κ → Matrix ι ι ℂ) :
    expectation v (∑ k ∈ s, A k) = ∑ k ∈ s, expectation v (A k) := by
  rw [expectation_as_dot, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl (fun _ _ => (expectation_as_dot _ _).symm)

private theorem expectation_smul {ι : Type*} [Fintype ι] (v : ι → ℂ) (c : ℂ) (A : Matrix ι ι ℂ) :
    expectation v (c • A) = c * expectation v A := by
  rw [expectation_as_dot, expectation_as_dot, Matrix.smul_mulVec, dotProduct_smul]
  rfl

noncomputable def probability (ψ : Config 6 → ℂ) (s : Fin 6 → Bool) : ℝ :=
  (expectation (double ψ) (swapPattern s)).re

theorem sectorProbability_transform (ψ : Config 6 → ℂ) (m : ℕ) :
    sectorLength ψ m =
      ∑ s : Fin 6 → Bool, TwoA27.shadowCoefficient m (TwoA27.swapWeight s) * probability ψ s := by
  have he (w : Fin 6 → Fin 4) : ‖expectation ψ (pauliWord w)‖^2 =
      (expectation (double ψ) (tensor (fun i => localPauli (w i)))).re := by
    rw [doubled_word_expectation, expectation_square_re_of_hermitian (pauliWord_hermitian w)]
  unfold sectorLength
  simp_rw [he]
  rw [← Complex.re_sum, ← expectation_sum, sector_operator_eq, expectation_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [expectation_smul]
  simp [Complex.mul_re, probability]

theorem probability_sum (ψ : Config 6 → ℂ) (hψ : (∑ x, ‖ψ x‖^2) = 1) :
    (∑ s : Fin 6 → Bool, probability ψ s) = 1 := by
  change (∑ s : Fin 6 → Bool, (expectation (double ψ) (swapPattern s)).re) = 1
  rw [← Complex.re_sum, ← expectation_sum, sum_patterns_eq_one, expectation_as_dot,
    Matrix.one_mulVec]
  have he : (star (double ψ) ⬝ᵥ double ψ).re = (∑ x : Config 6, ‖ψ x‖^2)^2 := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, double, Complex.normSq_mul]
    let e : PairConfig 6 ≃ Config 6 × Config 6 :=
      { toFun := fun a => (fun i => (a i).1, fun i => (a i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [show (∑ a : PairConfig 6, Complex.normSq (ψ (fun i => (a i).1)) *
        Complex.normSq (ψ (fun i => (a i).2))) =
      ∑ a : Config 6 × Config 6, Complex.normSq (ψ a.1) * Complex.normSq (ψ a.2) from
        e.sum_comp (fun a => Complex.normSq (ψ a.1) * Complex.normSq (ψ a.2))]
    rw [Fintype.sum_prod_type]
    change (∑ x : Config 6, ∑ y : Config 6, Complex.normSq (ψ x) * Complex.normSq (ψ y)) = _
    rw [← Fintype.sum_mul_sum, pow_two]
    simp only [Complex.sq_norm]
  rw [he, hψ, one_pow]

end ShadowQuantum
