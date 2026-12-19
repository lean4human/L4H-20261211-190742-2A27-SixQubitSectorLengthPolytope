import SectorBridge

open Matrix

namespace ShadowQuantum

private theorem full_weight_iff (s : Fin 6 → Bool) :
    TwoA27.swapWeight s = 6 ↔ s = (fun _ => true) := by
  constructor
  · intro h
    have hall := (Finset.card_eq_iff_eq_univ
      (Finset.univ.filter fun i : Fin 6 => s i = true)).mp (by
      rw [Fintype.card_fin]
      exact h)
    funext i
    have hi : i ∈ (Finset.univ.filter fun i : Fin 6 => s i = true) := by
      rw [hall]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · rintro rfl
    simp [TwoA27.swapWeight]

private theorem coeff_difference (k : ℕ) (hk : k ≤ 6) (he : Even k) :
    TwoA27.shadowCoefficient 3 k - 2 * TwoA27.shadowCoefficient 1 k =
      8 - (if k = 6 then 512 else 0) := by
  interval_cases k <;> norm_num at he
  all_goals norm_num [TwoA27.shadowCoefficient_binomial, Finset.sum_range_succ, Nat.choose]

private theorem probability_difference (ψ : Config 6 → ℂ) (s : Fin 6 → Bool) :
    (TwoA27.shadowCoefficient 3 (TwoA27.swapWeight s) -
      2 * TwoA27.shadowCoefficient 1 (TwoA27.swapWeight s)) * probability ψ s =
    8 * probability ψ s - if s = (fun _ => true) then 512 * probability ψ s else 0 := by
  have hle : TwoA27.swapWeight s ≤ 6 := by
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
  by_cases he : Even (TwoA27.swapWeight s)
  · rw [coeff_difference _ hle he, sub_mul]
    by_cases h : s = (fun _ => true)
    · simp [h, TwoA27.swapWeight]
    · have hn : TwoA27.swapWeight s ≠ 6 := fun heq => h ((full_weight_iff s).mp heq)
      simp [h, hn]
  · have hodd : Odd (minusCount s) := Nat.not_even_iff_odd.mp he
    have hz := pattern_odd_zero ψ s hodd
    simp [probability, hz]

theorem third_sector_spinFlip (ψ : Config 6 → ℂ) (hψ : (∑ x, ‖ψ x‖^2) = 1) :
    sectorLength ψ 3 = 2 * sectorLength ψ 1 + 8 -
      8 * Complex.normSq (star ψ ⬝ᵥ timeReverse ψ) := by
  have hdiff : sectorLength ψ 3 - 2 * sectorLength ψ 1 =
      8 - 8 * Complex.normSq (star ψ ⬝ᵥ timeReverse ψ) := by
    rw [sectorProbability_transform, sectorProbability_transform, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    simp_rw [← mul_assoc, ← sub_mul, probability_difference, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [probability_sum ψ hψ, mul_one]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hf : probability ψ (fun _ => true) = Complex.normSq (star ψ ⬝ᵥ timeReverse ψ) / 64 :=
      fullPattern_expectation ψ
    rw [hf]
    ring
  linarith

end ShadowQuantum
