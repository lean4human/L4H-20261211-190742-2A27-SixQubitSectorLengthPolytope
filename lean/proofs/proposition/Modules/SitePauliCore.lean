import SwapQuantum

open Matrix
open scoped BigOperators

namespace ShadowQuantum.SitePauli

def sigma (a : Fin 3) : Matrix Spin Spin ℂ :=
  fun x y => pauliEntry a.succ x y

noncomputable def localB (p : Fin 3 → ℝ) : Matrix Spin Spin ℂ :=
  ∑ a, (p a : ℂ) • sigma a

theorem localB_explicit (p : Fin 3 → ℝ) :
    localB p = !![(p 2 : ℂ), (p 0 : ℂ)-Complex.I*(p 1 : ℂ);
      (p 0 : ℂ)+Complex.I*(p 1 : ℂ), -(p 2 : ℂ)] := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    norm_num [localB,sigma,pauliEntry,Fin.sum_univ_three,Fin.succ,Matrix.sum_apply,Matrix.smul_apply] <;> ring

theorem localB_hermitian (p : Fin 3 → ℝ) : (localB p).IsHermitian := by
  rw [localB_explicit]
  ext x y
  fin_cases x <;> fin_cases y <;> simp [Matrix.conjTranspose_apply,star_mul,star_sub,star_add] <;> ring

theorem localB_sq (p : Fin 3 → ℝ) :
    localB p * localB p = ((∑ a, p a ^ 2 : ℝ) : ℂ) • (1 : Matrix Spin Spin ℂ) := by
  rw [localB_explicit]
  ext x y
  fin_cases x <;> fin_cases y <;> apply Complex.ext <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three,Matrix.smul_apply,
      Matrix.one_apply,Complex.mul_re,Complex.mul_im,pow_two] <;> ring

def liftSite {n : ℕ} (i : Fin n) (A : Matrix Spin Spin ℂ) :
    Matrix (Config n) (Config n) ℂ :=
  tensor (fun j => if j=i then A else 1)

theorem liftSite_apply {n : ℕ} (i : Fin n) (A : Matrix Spin Spin ℂ) (x y : Config n) :
    liftSite i A x y = A (x i) (y i) *
      ∏ j ∈ Finset.univ.erase i, (1 : Matrix Spin Spin ℂ) (x j) (y j) := by
  unfold liftSite tensor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]

noncomputable def liftSiteLinear {n : ℕ} (i : Fin n) :
    Matrix Spin Spin ℂ →ₗ[ℂ] Matrix (Config n) (Config n) ℂ where
  toFun := liftSite i
  map_add' A B := by
    ext x y
    simp only [liftSite_apply,Matrix.add_apply,add_mul]
  map_smul' c A := by
    ext x y
    simp only [liftSite_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc]

theorem liftSite_mul {n : ℕ} (i : Fin n) (A B : Matrix Spin Spin ℂ) :
    liftSite i A * liftSite i B = liftSite i (A*B) := by
  unfold liftSite
  rw [tensor_mul]
  congr 1
  funext j
  by_cases h : j=i <;> simp [h]

theorem liftSite_one {n : ℕ} (i : Fin n) : liftSite i 1 = 1 := by
  simp [liftSite,tensor_one]

theorem liftSite_adjoint {n : ℕ} (i : Fin n) (A : Matrix Spin Spin ℂ) :
    (liftSite i A)ᴴ = liftSite i Aᴴ := by
  unfold liftSite
  rw [tensor_adjoint]
  congr 1
  funext j
  by_cases h : j=i <;> simp [h]

def oneSiteWord {n : ℕ} (i : Fin n) (a : Fin 3) : Fin n → Fin 4 :=
  fun j => if j=i then a.succ else 0

def twoSiteWord {n : ℕ} (i j : Fin n) (a b : Fin 3) : Fin n → Fin 4 :=
  fun k => if k=i then a.succ else if k=j then b.succ else 0

def W {n : ℕ} (i : Fin n) (a : Fin 3) : Matrix (Config n) (Config n) ℂ :=
  pauliWord (oneSiteWord i a)

noncomputable def B {n : ℕ} (i : Fin n) (p : Fin 3 → ℝ) :
    Matrix (Config n) (Config n) ℂ :=
  ∑ a, (p a : ℂ) • W i a

theorem W_eq_liftSite {n : ℕ} (i : Fin n) (a : Fin 3) :
    W i a = liftSite i (sigma a) := by
  ext x y
  unfold W pauliWord oneSiteWord liftSite tensor sigma
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j=i <;> simp [h,pauliEntry,Matrix.one_apply]

theorem B_eq_liftSite {n : ℕ} (i : Fin n) (p : Fin 3 → ℝ) :
    B i p = liftSite i (localB p) := by
  change B i p = liftSiteLinear i (localB p)
  unfold B localB
  rw [map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro a _
  rw [W_eq_liftSite]
  rfl

theorem B_hermitian {n : ℕ} (i : Fin n) (p : Fin 3 → ℝ) :
    (B i p).IsHermitian := by
  rw [B_eq_liftSite,Matrix.IsHermitian,liftSite_adjoint,(localB_hermitian p).eq]

theorem B_sq {n : ℕ} (i : Fin n) (p : Fin 3 → ℝ) :
    B i p * B i p = ((∑ a, p a^2 : ℝ) : ℂ) • (1 : Matrix (Config n) (Config n) ℂ) := by
  rw [B_eq_liftSite,liftSite_mul,localB_sq]
  change liftSiteLinear i (((∑ a, p a^2 : ℝ) : ℂ) • 1) = _
  rw [map_smul]
  change ((∑ a, p a^2 : ℝ) : ℂ) • liftSite i 1 = _
  rw [liftSite_one]

theorem liftSite_commute {n : ℕ} {i j : Fin n} (hij : i≠j)
    (A B : Matrix Spin Spin ℂ) : Commute (liftSite i A) (liftSite j B) := by
  show liftSite i A * liftSite j B = liftSite j B * liftSite i A
  unfold liftSite
  rw [tensor_mul,tensor_mul]
  congr 1
  funext k
  by_cases hki : k=i
  · subst k
    simp [hij]
  · by_cases hkj : k=j
    · subst k
      simp [hij.symm]
    · simp [hki,hkj]

theorem B_commute {n : ℕ} {i j : Fin n} (hij : i≠j) (p q : Fin 3 → ℝ) :
    Commute (B i p) (B j q) := by
  rw [B_eq_liftSite,B_eq_liftSite]
  exact liftSite_commute hij _ _

theorem W_mul_W {n : ℕ} {i j : Fin n} (hij : i≠j) (a b : Fin 3) :
    W i a * W j b = pauliWord (twoSiteWord i j a b) := by
  rw [W_eq_liftSite,W_eq_liftSite]
  unfold liftSite
  rw [tensor_mul]
  change tensor _ = tensor (fun k => (fun x y => pauliEntry (twoSiteWord i j a b k) x y))
  congr 1
  funext k
  by_cases hki : k=i
  · subst k
    simp [twoSiteWord,hij]
    rfl
  · by_cases hkj : k=j
    · subst k
      simp [twoSiteWord,hij.symm]
      rfl
    · ext x y
      simp [twoSiteWord,hki,hkj,pauliEntry,Matrix.one_apply]

theorem B_mul_B {n : ℕ} {i j : Fin n} (hij : i≠j) (p q : Fin 3 → ℝ) :
    B i p * B j q = ∑ a : Fin 3, ∑ b : Fin 3,
      ((p a*q b : ℝ) : ℂ) • pauliWord (twoSiteWord i j a b) := by
  unfold B
  simp_rw [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,W_mul_W hij,Complex.ofReal_mul]



end ShadowQuantum.SitePauli
