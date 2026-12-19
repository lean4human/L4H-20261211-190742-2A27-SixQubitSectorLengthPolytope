import ShadowTable

open Finset Polynomial
open scoped BigOperators

namespace TwoA27

/-- Weight of a Pauli word, with zero denoting the identity. -/
def pauliWeight {ι : Type*} [Fintype ι] (w : ι → Fin 4) : ℕ :=
  (Finset.univ.filter fun i => w i ≠ 0).card

theorem pauli_product_generating {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 4 → ℂ) :
    (∏ i : ι, ∑ l : Fin 4, X ^ (if l = 0 then 0 else 1) * C (f i l)) =
      ∑ w : ι → Fin 4, X ^ pauliWeight w * C (∏ i, f i (w i)) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hw : (∑ i : ι, if w i = 0 then 0 else 1) = pauliWeight w := by
    calc
      _ = ∑ i : ι, if w i ≠ 0 then 1 else 0 := by
        exact Finset.sum_congr rfl fun i _ => by by_cases hh : w i = 0 <;> simp [hh]
      _ = _ := Finset.sum_boole _ _
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, hw]

theorem pauli_product_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 4 → ℂ) (m : ℕ) :
    (∏ i : ι, ∑ l : Fin 4, X ^ (if l = 0 then 0 else 1) * C (f i l)).coeff m =
      ∑ w ∈ Finset.univ.filter (fun w : ι → Fin 4 => pauliWeight w = m),
        ∏ i, f i (w i) := by
  rw [pauli_product_generating, finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  rw [mul_comm, coeff_C_mul_X_pow]
  simp only [eq_comm (a := m)]

/-- True marks the negative local swap eigenspace. -/
def swapWeight (b : Fin 6 → Bool) : ℕ :=
  (Finset.univ.filter fun i => b i = true).card

private theorem shadowPolynomial_map (k : ℕ) :
    (shadowPolynomial k).map Complex.ofRealHom =
      (1 + (X : ℂ[X])) ^ (6-k) * (1 + C (-3 : ℂ) * X) ^ k := by
  simp [shadowPolynomial]

theorem swap_product_generating (r : Fin 6 → Bool → ℂ) :
    (∏ i : Fin 6, ((1 + X) * C (r i false) + (1 + C (-3 : ℂ) * X) * C (r i true))) =
      ∑ b : Fin 6 → Bool, (shadowPolynomial (swapWeight b)).map Complex.ofRealHom *
        C (∏ i, r i (b i)) := by
  have he (i : Fin 6) :
      (1 + X) * C (r i false) + (1 + C (-3 : ℂ) * X) * C (r i true) =
        ∑ k : Bool, (if k = true then 1 + C (-3 : ℂ) * X else 1 + X) * C (r i k) := by
    simp [add_comm]
  simp_rw [he]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.prod_mul_distrib, ← map_prod, shadowPolynomial_map]
  congr 1
  have hcard :
      (Finset.univ.filter (fun i : Fin 6 => ¬ b i = true)).card = 6 - swapWeight b := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
      (fun i => b i = true)
    rw [Finset.card_univ, Fintype.card_fin] at h
    unfold swapWeight
    omega
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard]
  exact mul_comm _ _

theorem swap_product_coeff (r : Fin 6 → Bool → ℂ) (m : ℕ) :
    (∏ i : Fin 6, ((1 + X) * C (r i false) + (1 + C (-3 : ℂ) * X) * C (r i true))).coeff m =
      ∑ b : Fin 6 → Bool, (shadowCoefficient m (swapWeight b) : ℂ) * ∏ i, r i (b i) := by
  rw [swap_product_generating]
  simp only [finsetSum_coeff, coeff_mul_C, coeff_map, shadowCoefficient, Complex.ofRealHom_eq_coe]

end TwoA27
