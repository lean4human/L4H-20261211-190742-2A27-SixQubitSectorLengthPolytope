import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  let pauliEntry : Fin 4 → Fin 2 → Fin 2 → ℂ :=
    fun label row col =>
      if label = 0 then
        if row = col then 1 else 0
      else if label = 1 then
        if row = col then 0 else 1
      else if label = 2 then
        if row = col then 0 else if row = 0 then -Complex.I else Complex.I
      else
        if row ≠ col then 0 else if row = 0 then 1 else -1
  let sectorLength : ((Fin 6 → Fin 2) → ℂ) → ℕ → ℝ :=
    fun ψ m =>
      ∑ word ∈ Finset.univ.filter
          (fun word : Fin 6 → Fin 4 =>
            (Finset.univ.filter (fun i : Fin 6 => word i ≠ 0)).card = m),
        ‖∑ x : Fin 6 → Fin 2, ∑ y : Fin 6 → Fin 2,
          star (ψ x) * (∏ i : Fin 6, pauliEntry (word i) (x i) (y i)) * ψ y‖ ^ 2
  let sectorRange : Set (Fin 6 → ℝ) :=
    {s | ∃ ψ : (Fin 6 → Fin 2) → ℂ,
      (∑ x : Fin 6 → Fin 2, ‖ψ x‖ ^ 2) = 1 ∧
        ∀ m : Fin 6, s m = sectorLength ψ (m.val + 1)}
  ∃ vertices : Finset (Fin 6 → ℝ),
    sectorRange = convexHull ℝ (↑vertices : Set (Fin 6 → ℝ))
