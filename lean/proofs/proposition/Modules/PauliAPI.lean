import Mathlib

open scoped BigOperators

namespace TwoA27

abbrev BitString := Fin 6 → Fin 2
abbrev PauliWord := Fin 6 → Fin 4

def pauliEntry : Fin 4 → Fin 2 → Fin 2 → ℂ :=
  fun label row col =>
    if label = 0 then
      if row = col then 1 else 0
    else if label = 1 then
      if row = col then 0 else 1
    else if label = 2 then
      if row = col then 0 else if row = 0 then -Complex.I else Complex.I
    else
      if row ≠ col then 0 else if row = 0 then 1 else -1

def wordWeight (word : PauliWord) : ℕ :=
  (Finset.univ.filter fun i : Fin 6 => word i ≠ 0).card

def pauliMoment (ψ : BitString → ℂ) (word : PauliWord) : ℂ :=
  ∑ x : BitString, ∑ y : BitString,
    star (ψ x) * (∏ i : Fin 6, pauliEntry (word i) (x i) (y i)) * ψ y

noncomputable def sectorLength (ψ : BitString → ℂ) (m : ℕ) : ℝ :=
  ∑ word ∈ Finset.univ.filter (fun word : PauliWord => wordWeight word = m),
    ‖pauliMoment ψ word‖ ^ 2

end TwoA27
