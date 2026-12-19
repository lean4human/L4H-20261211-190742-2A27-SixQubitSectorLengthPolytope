import SwapQuantum

open Matrix
open scoped ComplexOrder

namespace ShadowQuantum

private theorem localSwap_projector (s : Bool) :
    localSwap * localProjector s = (if s then -1 else 1 : ℂ) • localProjector s := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases s <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [localSwap, localProjector, Matrix.one_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

def globalSwap (n : ℕ) : Matrix (PairConfig n) (PairConfig n) ℂ :=
  tensor (fun _ : Fin n => localSwap)

private def globalSwapEquiv (n : ℕ) : PairConfig n ≃ PairConfig n where
  toFun a i := (a i).swap
  invFun a i := (a i).swap
  left_inv a := by funext i; rfl
  right_inv a := by funext i; rfl

theorem globalSwap_eq {n : ℕ} (a b : PairConfig n) :
    globalSwap n a b = (1 : Matrix (PairConfig n) (PairConfig n) ℂ) a (globalSwapEquiv n b) := by
  change tensor (fun _ : Fin n => (1 : LocalOperator)) a (globalSwapEquiv n b) = _
  rw [tensor_one]

theorem globalSwap_double {n : ℕ} (ψ : Config n → ℂ) :
    globalSwap n *ᵥ double ψ = double ψ := by
  ext a
  change (∑ b : PairConfig n, globalSwap n a b * double ψ b) = double ψ a
  simp_rw [globalSwap_eq]
  let f (b : PairConfig n) := (1 : Matrix (PairConfig n) (PairConfig n) ℂ) a b * double ψ b
  have h : ∀ b : PairConfig n, double ψ (globalSwapEquiv n b) = double ψ b := by
    intro b
    change ψ (fun i => (b i).2) * ψ (fun i => (b i).1) = _
    exact mul_comm _ _
  calc
    _ = ∑ b : PairConfig n, f (globalSwapEquiv n b) := by simp only [f, h]
    _ = ∑ b : PairConfig n, f b := (globalSwapEquiv n).sum_comp f
    _ = _ := by simp [f, Matrix.one_apply]

def minusCount {n : ℕ} (s : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => s i = true).card

theorem pattern_parity_operator {n : ℕ} (s : Fin n → Bool) :
    globalSwap n * swapPattern s = (-1 : ℂ) ^ minusCount s • swapPattern s := by
  rw [globalSwap, swapPattern, tensor_mul]
  simp_rw [localSwap_projector]
  ext a b
  simp only [tensor, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  congr 1
  let u : Finset (Fin n) := Finset.univ
  let pred := fun i => s i = true
  let f := fun i => if pred i then (-1 : ℂ) else 1
  change (∏ i ∈ u, f i) = (-1 : ℂ) ^ (u.filter pred).card
  calc
    _ = (∏ i ∈ u.filter pred, f i) * (∏ i ∈ u.filter (fun i => ¬pred i), f i) :=
      (Finset.prod_filter_mul_prod_filter_not u pred f).symm
    _ = (∏ _ ∈ u.filter pred, (-1 : ℂ)) * (∏ _ ∈ u.filter (fun i => ¬pred i), (1 : ℂ)) := by
      congr 1
      · exact Finset.prod_congr rfl (fun i hi => by simp [f, (Finset.mem_filter.mp hi).2])
      · exact Finset.prod_congr rfl (fun i hi => by simp [f, (Finset.mem_filter.mp hi).2])
    _ = _ := by simp

private theorem globalSwap_selfAdjoint (n : ℕ) : (globalSwap n).IsHermitian := by
  rw [Matrix.IsHermitian, globalSwap, tensor_adjoint]
  congr 1
  funext i
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [localSwap, Matrix.one_apply, Matrix.conjTranspose_apply]

theorem pattern_odd_zero {n : ℕ} (ψ : Config n → ℂ) (s : Fin n → Bool)
    (hs : Odd (minusCount s)) :
    expectation (double ψ) (swapPattern s) = 0 := by
  rw [show expectation (double ψ) (swapPattern s) =
      star (double ψ) ⬝ᵥ (swapPattern s *ᵥ double ψ) by
    simp [expectation, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]]
  have h := globalSwap_double ψ
  have he : star (double ψ) ᵥ* globalSwap n = star (double ψ) := by
    have hh := congrArg star h
    rwa [Matrix.star_mulVec, (globalSwap_selfAdjoint n).eq] at hh
  have heq : star (double ψ) ⬝ᵥ (swapPattern s *ᵥ double ψ) =
      -(star (double ψ) ⬝ᵥ (swapPattern s *ᵥ double ψ)) := by
    conv_lhs => rw [← he]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, pattern_parity_operator,
      hs.neg_one_pow, Matrix.smul_mulVec, dotProduct_smul, neg_one_smul]
  exact self_eq_neg.mp heq

theorem sum_patterns_eq_one (n : ℕ) :
    ∑ s : Fin n → Bool, swapPattern s = 1 := by
  ext a b
  rw [← tensor_one SpinPair n]
  simp only [Matrix.sum_apply]
  change (∑ s : Fin n → Bool, ∏ i, localProjector (s i) (a i) (b i)) =
    ∏ i, (1 : LocalOperator) (a i) (b i)
  calc
    _ = ∏ i, ∑ s : Bool, localProjector s (a i) (b i) :=
      (Fintype.prod_sum (fun i (s : Bool) => localProjector s (a i) (b i))).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      have he := congrArg (fun A : LocalOperator => A (a i) (b i)) localProjector_sum
      rw [Fintype.sum_bool, add_comm]
      exact he

end ShadowQuantum
