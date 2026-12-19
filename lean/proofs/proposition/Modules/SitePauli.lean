import SitePauliCore
import SpinFlip

open Matrix
open scoped BigOperators

namespace ShadowQuantum.SitePauli

theorem epsilon_transpose : epsilonᵀ = -epsilon := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [epsilon,Matrix.transpose_apply]

theorem localB_epsilon_symmetric (p : Fin 3 → ℝ) :
    (localB p * epsilon)ᵀ = localB p * epsilon := by
  rw [localB_explicit]
  ext x y
  fin_cases x <;> fin_cases y <;>
    norm_num [epsilon,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_two]

theorem tensor_transpose {ι : Type*} {n : ℕ} (A : Fin n → Matrix ι ι ℂ) :
    (tensor A)ᵀ = tensor (fun i => (A i)ᵀ) := rfl

theorem B_spinFlip_skew (i : Fin 6) (p : Fin 3 → ℝ) :
    (B i p * fullSpinFlip 6)ᵀ = -(B i p * fullSpinFlip 6) := by
  rw [B_eq_liftSite]
  unfold liftSite fullSpinFlip
  rw [tensor_mul]
  have hf : (fun j : Fin 6 => (if j=i then localB p else 1)*epsilon) =
      fun j => if j=i then localB p*epsilon else epsilon := by
    funext j
    by_cases h : j=i <;> simp [h]
  rw [hf,tensor_transpose]
  ext x y
  change (∏ j : Fin 6, (if j=i then localB p*epsilon else epsilon) (y j) (x j)) =
      -(∏ j : Fin 6, (if j=i then localB p*epsilon else epsilon) (x j) (y j))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [eq_self, ite_true]
  have hloc := congrFun (congrFun (localB_epsilon_symmetric p) (x i)) (y i)
  change (localB p*epsilon) (y i) (x i) = (localB p*epsilon) (x i) (y i) at hloc
  rw [hloc]
  have hprod : (∏ j ∈ Finset.univ.erase i, (if j=i then localB p*epsilon else epsilon) (y j) (x j)) =
      ∏ j ∈ Finset.univ.erase i, -epsilon (x j) (y j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [(Finset.mem_erase.mp hj).1, ite_false]
    exact congrFun (congrFun epsilon_transpose (x j)) (y j)
  rw [hprod,Finset.prod_neg]
  have hcard : (Finset.univ.erase i).card=5 := by simp
  rw [hcard]
  norm_num
  have he : (∏ j ∈ Finset.univ.erase i, (if j=i then localB p*epsilon else epsilon) (x j) (y j)) =
      ∏ j ∈ Finset.univ.erase i, epsilon (x j) (y j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  rw [he]
  simp


end ShadowQuantum.SitePauli
