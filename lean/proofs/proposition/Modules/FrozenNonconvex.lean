import EndpointStates

namespace TwoA27

def frozenSectorRange : Set (Fin 6 → ℝ) :=
  {s | ∃ ψ : BitString → ℂ, (∑ x, ‖ψ x‖ ^ 2) = 1 ∧
    ∀ m : Fin 6, s m = sectorLength ψ (m.val + 1)}

theorem sectorRange_not_convex_of_no_midpoint
    (hNo : ∀ (ψ : BitString → ℂ), (∑ x, ‖ψ x‖ ^ 2) = 1 →
      sectorLength ψ 1 = 3 → sectorLength ψ 2 = 12 →
      sectorLength ψ 3 = 10 → False) : ¬ Convex ℝ frozenSectorRange := by
  intro hconv
  obtain ⟨ψ, hψ, hψ₁, hψ₂, hψ₃⟩ := attainable_zero_product_sector_triple
  obtain ⟨φ, hφ, hφ₁, hφ₂, hφ₃⟩ := attainable_triple_bell_sector_triple
  let a : Fin 6 → ℝ := fun m => sectorLength ψ (m.val + 1)
  let b : Fin 6 → ℝ := fun m => sectorLength φ (m.val + 1)
  have ha : a ∈ frozenSectorRange := ⟨ψ, hψ, fun _ => rfl⟩
  have hb : b ∈ frozenSectorRange := ⟨φ, hφ, fun _ => rfl⟩
  have hm : (1/2 : ℝ) • a + (1/2 : ℝ) • b ∈ frozenSectorRange :=
    hconv ha hb (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ω, hω, hw⟩ := hm
  have hhalf (m : Fin 6) : (1/2 : ℝ) * a m + (1/2 : ℝ) * b m =
      sectorLength ω (m.val + 1) := hw m
  have h₁ := hhalf 0
  have h₂ := hhalf 1
  have h₃ := hhalf 2
  change 1/2 * sectorLength ψ 1 + 1/2 * sectorLength φ 1 = sectorLength ω 1 at h₁
  change 1/2 * sectorLength ψ 2 + 1/2 * sectorLength φ 2 = sectorLength ω 2 at h₂
  change 1/2 * sectorLength ψ 3 + 1/2 * sectorLength φ 3 = sectorLength ω 3 at h₃
  rw [hψ₁, hφ₁] at h₁
  rw [hψ₂, hφ₂] at h₂
  rw [hψ₃, hφ₃] at h₃
  exact hNo ω hω (by linarith only [h₁]) (by linarith only [h₂]) (by linarith only [h₃])

end TwoA27
