import SwapQuantum

open Matrix
open scoped ComplexOrder

namespace ShadowQuantum

def epsilon : Matrix Spin Spin ℂ := !![0, 1; -1, 0]

def singlet (a : SpinPair) : ℂ := epsilon a.1 a.2

theorem localProjector_true_eq :
    localProjector true = (1 / 2 : ℂ) • Matrix.vecMulVec singlet (star singlet) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [localProjector, localSwap, singlet, epsilon, Matrix.one_apply,
      Matrix.vecMulVec_apply]

def fullSpinFlip (n : ℕ) : Matrix (Config n) (Config n) ℂ :=
  tensor (fun _ : Fin n => epsilon)

def timeReverse {n : ℕ} (ψ : Config n → ℂ) : Config n → ℂ :=
  fullSpinFlip n *ᵥ star ψ

def singletProduct {n : ℕ} (a : PairConfig n) : ℂ :=
  ∏ i, singlet (a i)

theorem fullProjector_eq (n : ℕ) :
    swapPattern (fun _ : Fin n => true) =
      ((1 / 2 : ℂ)^n) • Matrix.vecMulVec (singletProduct (n := n)) (star singletProduct) := by
  ext a b
  simp only [swapPattern, tensor, localProjector_true_eq, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.star_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, singletProduct, star_prod]

private theorem epsilon_adjoint_mul : epsilonᴴ * epsilon = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [epsilon, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]

theorem spinFlip_adjoint_mul (n : ℕ) :
    (fullSpinFlip n)ᴴ * fullSpinFlip n = 1 := by
  simp [fullSpinFlip, tensor_adjoint, tensor_mul, epsilon_adjoint_mul, tensor_one]

theorem expectation_as_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) (A : Matrix ι ι ℂ) :
    expectation v A = star v ⬝ᵥ (A *ᵥ v) := by
  simp [expectation, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem dyad_expectation {ι : Type*} [Fintype ι] (x v : ι → ℂ) (c : ℂ) :
    expectation v (c • Matrix.vecMulVec x (star x)) =
      c * (Complex.normSq (star x ⬝ᵥ v) : ℂ) := by
  rw [expectation_as_dot, Matrix.smul_mulVec, dotProduct_smul, Matrix.vecMulVec_mulVec,
    dotProduct_smul]
  have he : star v ⬝ᵥ x = star (star x ⬝ᵥ v) := star_dotProduct v x
  rw [he]
  change c * (star (star x ⬝ᵥ v) * (star x ⬝ᵥ v)) = _
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]

theorem dyad_timeReverse_overlap {n : ℕ} (ψ : Config n → ℂ) :
    star (singletProduct (n := n)) ⬝ᵥ double ψ = star (star ψ ⬝ᵥ timeReverse ψ) := by
  let e : PairConfig n ≃ Config n × Config n :=
    { toFun := fun a => (fun i => (a i).1, fun i => (a i).2)
      invFun := fun p i => (p.1 i,p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have ht : (star (singletProduct (n := n)) ⬝ᵥ double ψ) =
      ∑ p : Config n × Config n, (∏ i, star (epsilon (p.1 i) (p.2 i))) *
        (ψ p.1 * ψ p.2) := by
    unfold dotProduct
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro a ha
    simp [e, double, singletProduct, singlet, star_prod]
  rw [ht, Fintype.sum_prod_type, dotProduct, star_sum]
  simp_rw [Pi.star_apply, timeReverse, Matrix.mulVec, dotProduct, Finset.mul_sum,
    star_sum, star_mul', star_star, fullSpinFlip, tensor, star_prod]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  have hstar : star ((star ψ) y) = ψ y := by
    change (star (star ψ)) y = ψ y
    rw [star_star]
  rw [hstar]
  ring

theorem fullPattern_expectation (ψ : Config 6 → ℂ) :
    (expectation (double ψ) (swapPattern fun _ : Fin 6 => true)).re =
      Complex.normSq (star ψ ⬝ᵥ timeReverse ψ) / 64 := by
  rw [fullProjector_eq, dyad_expectation, dyad_timeReverse_overlap, Complex.star_def,
    Complex.normSq_conj]
  have he : (1 / 2 : ℂ) ^ (6 : ℕ) = ((1 / 64 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [he, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

end ShadowQuantum
