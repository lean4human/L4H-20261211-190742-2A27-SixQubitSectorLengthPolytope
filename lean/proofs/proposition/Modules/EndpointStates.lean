import PauliAPI

open scoped BigOperators

namespace TwoA27

def zeroProductState : BitString → ℂ := Pi.single (fun _ => 0) 1

theorem zeroProductState_normalized : (∑ x, ‖zeroProductState x‖ ^ 2) = 1 := by
  simp [zeroProductState, Pi.single_apply, apply_ite]

private theorem zero_product_moment (word : PauliWord) :
    pauliMoment zeroProductState word = ∏ i : Fin 6, pauliEntry (word i) 0 0 := by
  unfold pauliMoment
  rw [Finset.sum_eq_single (fun _ => 0)]
  · rw [Finset.sum_eq_single (fun _ => 0)]
    · simp [zeroProductState]
    · intro y _ hy
      simp [zeroProductState, hy]
    · simp
  · intro x _ hx
    simp [zeroProductState, Pi.single_apply, hx]
  · simp

def zeroWord (word : PauliWord) : Prop := ∀ i, word i = 0 ∨ word i = 3

instance (word : PauliWord) : Decidable (zeroWord word) :=
  inferInstanceAs (Decidable (∀ i, word i = 0 ∨ word i = 3))

private theorem zero_moment_sq (word : PauliWord) :
    ‖pauliMoment zeroProductState word‖ ^ 2 = if zeroWord word then 1 else 0 := by
  rw [zero_product_moment]
  by_cases h : zeroWord word
  · rw [ite_eq_left h]
    have hp : (∏ i : Fin 6, pauliEntry (word i) 0 0) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      obtain hi | hi := h i <;> simp [hi, pauliEntry]
    rw [hp, norm_one, one_pow]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hz : pauliEntry (word i) 0 0 = 0 := by
      revert hi
      generalize word i = label
      fin_cases label <;> norm_num [pauliEntry]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, norm_zero]
    norm_num

abbrev ThreeBits := Fin 2 × Fin 2 × Fin 2

def pairedBasis (bits : ThreeBits) : BitString :=
  ![bits.1, bits.1, bits.2.1, bits.2.1, bits.2.2, bits.2.2]

private theorem pairedBasis_injective : Function.Injective pairedBasis := by
  intro x y h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 2) (congrFun h 4))

noncomputable def tripleBellState (x : BitString) : ℂ := by
  classical
  exact if x ∈ Set.range pairedBasis then (Real.sqrt (1 / 8 : ℝ) : ℂ) else 0

private theorem tripleBellState_on_support (x : ThreeBits) :
    tripleBellState (pairedBasis x) = (Real.sqrt (1 / 8 : ℝ) : ℂ) := by
  classical
  exact ite_eq_left ⟨x,rfl⟩

private theorem tripleBellState_off_support (x : BitString) (hx : ∀ y, pairedBasis y ≠ x) :
    tripleBellState x = 0 := by
  classical
  exact ite_eq_right (fun h => hx h.choose h.choose_spec)

private theorem sum_pairedBasis {R : Type*} [AddCommMonoid R] (f : BitString → R)
    (hzero : ∀ x, (∀ y, pairedBasis y ≠ x) → f x = 0) :
    (∑ x : BitString, f x) = ∑ y : ThreeBits, f (pairedBasis y) := by
  classical
  let e : ThreeBits ↪ BitString := ⟨pairedBasis,pairedBasis_injective⟩
  change (∑ x : BitString, f x) = ∑ y : ThreeBits, f (e y)
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  exact hzero x fun y hy => hx (Finset.mem_map.mpr ⟨y, Finset.mem_univ _, hy⟩)

theorem tripleBellState_normalized : (∑ x, ‖tripleBellState x‖ ^ 2) = 1 := by
  rw [sum_pairedBasis (fun x => ‖tripleBellState x‖ ^ 2)]
  · simp only [tripleBellState_on_support, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : 0 ≤ (1 / 8 : ℝ))]
    norm_num [Fintype.card_prod]
  · intro x hx
    simp [tripleBellState_off_support x hx]

private def pairMoment (a b : Fin 4) : ℂ :=
  ∑ x : Fin 2, ∑ y : Fin 2, pauliEntry a x y * pauliEntry b x y

private theorem norm_pairMoment (a b : Fin 4) :
    ‖pairMoment a b‖ = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pairMoment, Fin.sum_univ_two, pauliEntry, Complex.I_sq]

private theorem sum_threeBits (f g k : Fin 2 → ℂ) :
    (∑ x : ThreeBits, f x.1 * g x.2.1 * k x.2.2) =
      (∑ a, f a) * (∑ b, g b) * (∑ c, k c) := by
  simp only [Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem prod_pairedBasis (word : PauliWord) (x y : ThreeBits) :
    (∏ i : Fin 6, pauliEntry (word i) (pairedBasis x i) (pairedBasis y i)) =
      (pauliEntry (word 0) x.1 y.1 * pauliEntry (word 1) x.1 y.1) *
      (pauliEntry (word 2) x.2.1 y.2.1 * pauliEntry (word 3) x.2.1 y.2.1) *
      (pauliEntry (word 4) x.2.2 y.2.2 * pauliEntry (word 5) x.2.2 y.2.2) := by
  simp [Fin.prod_univ_succ, pairedBasis]
  ring

private theorem triple_bell_moment (word : PauliWord) :
    pauliMoment tripleBellState word =
      (1/8 : ℂ) * (pairMoment (word 0) (word 1) * pairMoment (word 2) (word 3) *
        pairMoment (word 4) (word 5)) := by
  have hscale : ((Real.sqrt (1/8 : ℝ) : ℂ)) * (Real.sqrt (1/8 : ℝ) : ℂ) = 1/8 := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/8)]
    norm_num
  have hinner (x : ThreeBits) :
      (∑ y : BitString,
          star (tripleBellState (pairedBasis x)) *
            (∏ i : Fin 6, pauliEntry (word i) (pairedBasis x i) (y i)) * tripleBellState y) =
      (1/8 : ℂ) *
        ((∑ y : Fin 2, pauliEntry (word 0) x.1 y * pauliEntry (word 1) x.1 y) *
         (∑ y : Fin 2, pauliEntry (word 2) x.2.1 y * pauliEntry (word 3) x.2.1 y) *
         (∑ y : Fin 2, pauliEntry (word 4) x.2.2 y * pauliEntry (word 5) x.2.2 y)) := by
    rw [sum_pairedBasis]
    · simp only [tripleBellState_on_support, Complex.star_def, Complex.conj_ofReal, prod_pairedBasis]
      simp_rw [mul_right_comm (Real.sqrt (1/8 : ℝ) : ℂ), hscale, ← Finset.mul_sum]
      exact congrArg ((1/8 : ℂ) * ·) (sum_threeBits
        (fun y => pauliEntry (word 0) x.1 y * pauliEntry (word 1) x.1 y)
        (fun y => pauliEntry (word 2) x.2.1 y * pauliEntry (word 3) x.2.1 y)
        (fun y => pauliEntry (word 4) x.2.2 y * pauliEntry (word 5) x.2.2 y))
    · intro y hy
      simp [tripleBellState_off_support y hy]
  unfold pauliMoment
  rw [sum_pairedBasis]
  · simp only [hinner, ← Finset.mul_sum]
    exact congrArg ((1/8 : ℂ) * ·) (sum_threeBits
      (fun x => ∑ y, pauliEntry (word 0) x y * pauliEntry (word 1) x y)
      (fun x => ∑ y, pauliEntry (word 2) x y * pauliEntry (word 3) x y)
      (fun x => ∑ y, pauliEntry (word 4) x y * pauliEntry (word 5) x y))
  · intro x hx
    simp [tripleBellState_off_support x hx]

def pairedWord (word : PauliWord) : Prop :=
  word 0 = word 1 ∧ word 2 = word 3 ∧ word 4 = word 5

instance (word : PauliWord) : Decidable (pairedWord word) :=
  inferInstanceAs (Decidable (word 0 = word 1 ∧ word 2 = word 3 ∧ word 4 = word 5))

private theorem triple_bell_moment_sq (word : PauliWord) :
    ‖pauliMoment tripleBellState word‖ ^ 2 = if pairedWord word then 1 else 0 := by
  rw [triple_bell_moment, norm_mul, norm_mul, norm_mul, norm_pairMoment, norm_pairMoment,
    norm_pairMoment]
  by_cases h₁ : word 0 = word 1 <;> by_cases h₂ : word 2 = word 3 <;>
    by_cases h₃ : word 4 = word 5 <;> norm_num [pairedWord,h₁,h₂,h₃]

private def selectedCount (p : PauliWord → Prop) [DecidablePred p] (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun word : PauliWord => wordWeight word = m ∧ p word)).card

private theorem sectorLength_eq_count (ψ : BitString → ℂ) (p : PauliWord → Prop)
    [DecidablePred p] (hψ : ∀ word, ‖pauliMoment ψ word‖ ^ 2 = if p word then 1 else 0)
    (m : ℕ) : sectorLength ψ m = selectedCount p m := by
  unfold sectorLength selectedCount
  simp_rw [hψ, ← Finset.sum_filter]
  rw [Finset.filter_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem zero_counts :
    selectedCount zeroWord 1 = 6 ∧ selectedCount zeroWord 2 = 15 ∧
      selectedCount zeroWord 3 = 20 := by decide +kernel

private theorem bell_counts :
    selectedCount pairedWord 1 = 0 ∧ selectedCount pairedWord 2 = 9 ∧
      selectedCount pairedWord 3 = 0 := by decide +kernel

theorem attainable_zero_product_sector_triple :
    ∃ ψ : BitString → ℂ, (∑ x, ‖ψ x‖ ^ 2) = 1 ∧
      sectorLength ψ 1 = 6 ∧ sectorLength ψ 2 = 15 ∧ sectorLength ψ 3 = 20 := by
  refine ⟨zeroProductState, zeroProductState_normalized, ?_⟩
  simp only [sectorLength_eq_count _ zeroWord zero_moment_sq, zero_counts.1,
    zero_counts.2.1, zero_counts.2.2, Nat.cast_ofNat, and_self]

theorem attainable_triple_bell_sector_triple :
    ∃ ψ : BitString → ℂ, (∑ x, ‖ψ x‖ ^ 2) = 1 ∧
      sectorLength ψ 1 = 0 ∧ sectorLength ψ 2 = 9 ∧ sectorLength ψ 3 = 0 := by
  refine ⟨tripleBellState, tripleBellState_normalized, ?_⟩
  simp only [sectorLength_eq_count _ pairedWord triple_bell_moment_sq, bell_counts.1,
    bell_counts.2.1, bell_counts.2.2, Nat.cast_ofNat, Nat.cast_zero, and_self]

end TwoA27
