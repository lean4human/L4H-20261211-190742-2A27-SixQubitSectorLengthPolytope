import Mathlib

open Matrix
open scoped ComplexOrder

namespace ShadowQuantum

abbrev Spin := Fin 2
abbrev SpinPair := Spin × Spin
abbrev LocalOperator := Matrix SpinPair SpinPair ℂ
abbrev Config (n : ℕ) := Fin n → Spin
abbrev PairConfig (n : ℕ) := Fin n → SpinPair

def pauliEntry (label : Fin 4) (row col : Spin) : ℂ :=
  if label = 0 then
    if row = col then 1 else 0
  else if label = 1 then
    if row = col then 0 else 1
  else if label = 2 then
    if row = col then 0 else if row = 0 then -Complex.I else Complex.I
  else
    if row ≠ col then 0 else if row = 0 then 1 else -1

def localPauli (k : Fin 4) : LocalOperator :=
  fun a b => pauliEntry k a.1 b.1 * pauliEntry k a.2 b.2

def localSwap : LocalOperator := fun a b => (1 : LocalOperator) a b.swap

noncomputable def localProjector (minus : Bool) : LocalOperator :=
  (1 / 2 : ℂ) • ((1 : LocalOperator) + if minus then -localSwap else localSwap)

theorem localPauli_zero : localPauli 0 = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [localPauli, pauliEntry, Matrix.one_apply]

theorem localPauli_sum : (∑ k : Fin 3, localPauli k.succ) = (2 : ℂ) • localSwap - 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [localPauli, pauliEntry, localSwap, Matrix.one_apply, Complex.I_sq,
      Fin.sum_univ_three, Fin.succ]

private theorem localSwap_sq : localSwap * localSwap = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [localSwap, Matrix.one_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

private theorem localSwap_herm : localSwap.IsHermitian := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [localSwap, Matrix.one_apply, Matrix.conjTranspose_apply]

theorem localProjector_sum :
    localProjector false + localProjector true = (1 : LocalOperator) := by
  simp only [localProjector, Bool.false_eq_true, ite_false, ite_true, ← smul_add]
  rw [show (1 + localSwap) + (1 + -localSwap) = (2 : ℂ) • (1 : LocalOperator) by
    rw [two_smul]; abel, smul_smul]
  norm_num

theorem localProjector_difference :
    localProjector false - (3 : ℂ) • localProjector true = 2 • localSwap - 1 := by
  simp only [localProjector, Bool.false_eq_true, ite_false, ite_true, smul_smul, smul_add, smul_neg,
    two_smul]
  module

theorem localProjector_square (minus : Bool) :
    localProjector minus * localProjector minus = localProjector minus := by
  cases minus <;>
    simp only [localProjector, Bool.false_eq_true, ite_false, ite_true,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, localSwap_sq, smul_add, smul_smul,
      smul_neg] <;> module

theorem localProjector_herm (minus : Bool) : (localProjector minus).IsHermitian := by
  cases minus <;>
    simp [Matrix.IsHermitian, localProjector, Matrix.conjTranspose_smul, localSwap_herm.eq]

def tensor {ι : Type*} {n : ℕ} (A : Fin n → Matrix ι ι ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  fun a b => ∏ i, A i (a i) (b i)

theorem tensor_mul {ι : Type*} [Fintype ι] {n : ℕ} (A B : Fin n → Matrix ι ι ℂ) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext a b
  change (∑ z : Fin n → ι, (∏ i, A i (a i) (z i)) * (∏ i, B i (z i) (b i))) =
    ∏ i, ∑ j : ι, A i (a i) j * B i j (b i)
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (j : ι) => A i (a i) j * B i j (b i))).symm

theorem tensor_adjoint {ι : Type*} {n : ℕ} (A : Fin n → Matrix ι ι ℂ) :
    (tensor A)ᴴ = tensor (fun i => (A i)ᴴ) := by
  ext a b
  simp [tensor, Matrix.conjTranspose_apply]

theorem tensor_one (ι : Type*) [DecidableEq ι] (n : ℕ) :
    tensor (fun _ : Fin n => (1 : Matrix ι ι ℂ)) = 1 := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [tensor]
  have hi : ∃ i : Fin n, a i ≠ b i := by
    by_contra! hd
    exact h (funext hd)
  obtain ⟨i,hi⟩ := hi
  rw [Matrix.one_apply_ne h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

noncomputable def swapPattern {n : ℕ} (mask : Fin n → Bool) :
    Matrix (PairConfig n) (PairConfig n) ℂ :=
  tensor (fun i => localProjector (mask i))

theorem pattern_square {n : ℕ} (mask : Fin n → Bool) :
    swapPattern mask * swapPattern mask = swapPattern mask := by
  simp [swapPattern, tensor_mul, localProjector_square]

theorem pattern_herm {n : ℕ} (mask : Fin n → Bool) : (swapPattern mask).IsHermitian := by
  simp [Matrix.IsHermitian, swapPattern, tensor_adjoint, fun i => (localProjector_herm i).eq]

theorem pattern_posSemidef {n : ℕ} (mask : Fin n → Bool) : (swapPattern mask).PosSemidef := by
  have hh := Matrix.posSemidef_conjTranspose_mul_self (swapPattern mask)
  rwa [(pattern_herm mask).eq, pattern_square] at hh

def double {n : ℕ} (ψ : Config n → ℂ) (a : PairConfig n) : ℂ :=
  ψ (fun i => (a i).1) * ψ (fun i => (a i).2)

def pauliWord {n : ℕ} (w : Fin n → Fin 4) :
    Matrix (Config n) (Config n) ℂ :=
  fun a b => ∏ i, pauliEntry (w i) (a i) (b i)

def expectation {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (W : Matrix ι ι ℂ) : ℂ :=
  ∑ x, ∑ y, star (ψ x) * W x y * ψ y

def pairedEquiv (n : ℕ) : PairConfig n ≃ Config n × Config n where
  toFun a := (fun i => (a i).1, fun i => (a i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv a := by funext i; rfl
  right_inv p := rfl

private theorem expectation_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (v : κ → ℂ) (A : Matrix κ κ ℂ) :
    expectation (v ∘ e) (A.submatrix e e) = expectation v A := by
  change (∑ x : ι, ∑ y : ι, star (v (e x)) * A (e x) (e y) * v (e y)) = _
  calc
    _ = ∑ x : ι, ∑ y : κ, star (v (e x)) * A (e x) y * v y := by
      apply Finset.sum_congr rfl
      intro x hx
      exact e.sum_comp (fun y => star (v (e x)) * A (e x) y * v y)
    _ = _ := e.sum_comp (fun x => ∑ y : κ, star (v x) * A x y * v y)

private theorem product_expectation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → ℂ) (w : κ → ℂ) (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    expectation (fun p : ι × κ => v p.1 * w p.2)
      (fun p q => A p.1 q.1 * B p.2 q.2) = expectation v A * expectation w B := by
  unfold expectation
  simp only [Fintype.sum_prod_type, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [show (∑ x : ι, ∑ y : κ, ∑ a : ι, ∑ b : κ,
        (star (v x) * star (w y)) * (A x a * B y b) * (v a * w b)) =
      ∑ x : ι, ∑ a : ι, ∑ y : κ, ∑ b : κ,
        (star (v x) * star (w y)) * (A x a * B y b) * (v a * w b) by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem doubled_word_expectation {n : ℕ} (ψ : Config n → ℂ) (w : Fin n → Fin 4) :
    expectation (double ψ) (tensor (fun i => localPauli (w i))) =
      (expectation ψ (pauliWord w))^2 := by
  unfold double
  let A : Matrix (Config n × Config n) (Config n × Config n) ℂ :=
    fun p q => pauliWord w p.1 q.1 * pauliWord w p.2 q.2
  have hprod : tensor (fun i => localPauli (w i)) =
      A.submatrix (pairedEquiv n) (pairedEquiv n) := by
    ext a b
    change (∏ i, pauliEntry (w i) (a i).1 (b i).1 * pauliEntry (w i) (a i).2 (b i).2) =
      (∏ i, pauliEntry (w i) (a i).1 (b i).1) * (∏ i, pauliEntry (w i) (a i).2 (b i).2)
    exact Finset.prod_mul_distrib
  rw [hprod]
  change expectation ((fun p : Config n × Config n => ψ p.1 * ψ p.2) ∘ pairedEquiv n) _ = _
  rw [expectation_reindex, show (expectation (fun p : Config n × Config n => ψ p.1 * ψ p.2) A) =
    expectation ψ (pauliWord w) * expectation ψ (pauliWord w) from product_expectation _ _ _ _,
    pow_two]

end ShadowQuantum
