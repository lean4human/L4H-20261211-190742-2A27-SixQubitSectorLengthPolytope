import PauliAPI

open Finset
open scoped BigOperators

namespace TwoA27

def oneWord (i : Fin 6) (a : Fin 3) : PauliWord := Pi.single i a.succ

def twoWord (i j : Fin 6) (a b : Fin 3) : PauliWord :=
  fun k => if k = i then a.succ else if k = j then b.succ else 0

private def pauliSupport (w : PauliWord) : Finset (Fin 6) :=
  univ.filter fun k => w k ≠ 0

private theorem mem_pauliSupport (w : PauliWord) (k : Fin 6) :
    k ∈ pauliSupport w ↔ w k ≠ 0 := by
  simp [pauliSupport]

private theorem oneWord_support (i : Fin 6) (a : Fin 3) :
    pauliSupport (oneWord i a) = {i} := by
  ext k
  by_cases h : k = i
  · subst k
    simp [mem_pauliSupport, oneWord]
  · simp [mem_pauliSupport, oneWord, h]

private theorem twoWord_support (i j : Fin 6) (a b : Fin 3) :
    pauliSupport (twoWord i j a b) = {i,j} := by
  ext k
  by_cases hi : k = i
  · simp [mem_pauliSupport, twoWord, hi]
  · by_cases hj : k = j
    · subst k
      simp [mem_pauliSupport, twoWord, hi]
    · simp [mem_pauliSupport, twoWord, hi, hj]

theorem wordWeight_oneWord (i : Fin 6) (a : Fin 3) : wordWeight (oneWord i a) = 1 := by
  change (pauliSupport (oneWord i a)).card = 1
  rw [oneWord_support, card_singleton]

theorem wordWeight_twoWord {i j : Fin 6} (hij : i ≠ j) (a b : Fin 3) :
    wordWeight (twoWord i j a b) = 2 := by
  change (pauliSupport (twoWord i j a b)).card = 2
  rw [twoWord_support]
  exact card_eq_two.mpr ⟨i,j,hij,rfl⟩

private theorem oneWord_reconstruct (w : PauliWord) (h : wordWeight w = 1) :
    ∃ i a, oneWord i a = w := by
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (pauliSupport w).card = 1 from h)
  have hne := (mem_pauliSupport w i).mp (hi.symm ▸ mem_singleton_self i)
  obtain ⟨a,ha⟩ := Fin.exists_succ_eq_of_ne_zero hne
  refine ⟨i,a,?_⟩
  funext k
  by_cases hk : k = i
  · subst k
    simpa [oneWord] using ha
  · have hzero : w k = 0 := by
      by_contra hne'
      have hm := (mem_pauliSupport w k).mpr hne'
      rw [hi, mem_singleton] at hm
      exact hk hm
    simp [oneWord, hk, hzero]

private theorem twoWord_reconstruct_of_support (w : PauliWord) {i j : Fin 6}
    (hij : i ≠ j) (hs : pauliSupport w = {i,j}) :
    ∃ a b, twoWord i j a b = w := by
  have hi := (mem_pauliSupport w i).mp (hs.symm ▸ mem_insert_self i {j})
  have hj := (mem_pauliSupport w j).mp (hs.symm ▸ mem_insert_of_mem (mem_singleton_self j))
  obtain ⟨a,ha⟩ := Fin.exists_succ_eq_of_ne_zero hi
  obtain ⟨b,hb⟩ := Fin.exists_succ_eq_of_ne_zero hj
  refine ⟨a,b,?_⟩
  funext k
  by_cases hki : k = i
  · subst k
    simpa [twoWord] using ha
  · by_cases hkj : k = j
    · subst k
      simpa [twoWord, hij.symm] using hb
    · have hzero : w k = 0 := by
        by_contra hne'
        have hm := (mem_pauliSupport w k).mpr hne'
        rw [hs, mem_insert, mem_singleton] at hm
        exact hm.elim hki hkj
      simp [twoWord, hki, hkj, hzero]

private theorem twoWord_reconstruct (w : PauliWord) (h : wordWeight w = 2) :
    ∃ i j a b, i < j ∧ twoWord i j a b = w := by
  obtain ⟨i,j,hij,hs⟩ := card_eq_two.mp (show (pauliSupport w).card = 2 from h)
  obtain hlt | hlt := lt_or_gt_of_ne hij
  · obtain ⟨a,b,he⟩ := twoWord_reconstruct_of_support w hij hs
    exact ⟨i,j,a,b,hlt,he⟩
  · obtain ⟨a,b,he⟩ := twoWord_reconstruct_of_support w hij.symm
      (hs.trans (Finset.pair_comm i j))
    exact ⟨j,i,a,b,hlt,he⟩

private theorem oneWord_injective :
    Function.Injective (fun p : Fin 6 × Fin 3 => oneWord p.1 p.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hs := congrArg pauliSupport h
  change pauliSupport (oneWord i a) = pauliSupport (oneWord j b) at hs
  rw [oneWord_support, oneWord_support, singleton_inj] at hs
  subst j
  have hl := congrFun h i
  have he : a.succ = b.succ := by simpa [oneWord] using hl
  exact Prod.ext rfl (Fin.succ_injective _ he)

private theorem ordered_pair_eq {i j k l : Fin 6} (hij : i < j) (hkl : k < l)
    (h : ({i,j} : Finset (Fin 6)) = {k,l}) : i = k ∧ j = l := by
  have hi : i = k ∨ i = l := by
    have hm : i ∈ ({k,l} : Finset (Fin 6)) := h ▸ mem_insert_self i {j}
    simpa only [mem_insert, mem_singleton] using hm
  have hj : j = k ∨ j = l := by
    have hm : j ∈ ({k,l} : Finset (Fin 6)) := h ▸ mem_insert_of_mem (mem_singleton_self j)
    simpa only [mem_insert, mem_singleton] using hm
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> omega

private theorem twoWord_injective {i j k l : Fin 6} {a b c d : Fin 3}
    (hij : i < j) (hkl : k < l) (h : twoWord i j a b = twoWord k l c d) :
    i = k ∧ j = l ∧ a = c ∧ b = d := by
  have hs := congrArg pauliSupport h
  rw [twoWord_support, twoWord_support] at hs
  obtain ⟨rfl,rfl⟩ := ordered_pair_eq hij hkl hs
  have ha : a.succ = c.succ := by simpa [twoWord] using congrFun h i
  have hb : b.succ = d.succ := by simpa [twoWord, hij.ne'] using congrFun h j
  exact ⟨rfl,rfl,Fin.succ_injective _ ha,Fin.succ_injective _ hb⟩

theorem sum_weight_one {M : Type*} [AddCommMonoid M] (f : PauliWord → M) :
    (∑ w ∈ univ.filter (fun w : PauliWord => wordWeight w = 1), f w) =
      ∑ i : Fin 6, ∑ a : Fin 3, f (oneWord i a) := by
  calc
    _ = ∑ p : Fin 6 × Fin 3, f (oneWord p.1 p.2) := by
      symm
      refine sum_bij (fun p : Fin 6 × Fin 3 => fun _ => oneWord p.1 p.2) ?_ ?_ ?_ ?_
      · intro p _
        exact mem_filter.mpr ⟨mem_univ _, wordWeight_oneWord _ _⟩
      · intro p _ q _ h
        exact oneWord_injective h
      · intro w hw
        obtain ⟨i,a,he⟩ := oneWord_reconstruct w (mem_filter.mp hw).2
        exact ⟨(i,a),mem_univ _,he⟩
      · intro p _
        rfl
    _ = _ := Fintype.sum_prod_type _

theorem sum_weight_two {M : Type*} [AddCommMonoid M] (f : PauliWord → M) :
    (∑ w ∈ univ.filter (fun w : PauliWord => wordWeight w = 2), f w) =
      ∑ i : Fin 6, ∑ j ∈ univ.filter (fun j : Fin 6 => i < j),
        ∑ a : Fin 3, ∑ b : Fin 3, f (twoWord i j a b) := by
  let T := Fin 6 × Fin 6 × Fin 3 × Fin 3
  let t := (univ : Finset T).filter (fun p => p.1 < p.2.1)
  let injectWord (p : T) := twoWord p.1 p.2.1 p.2.2.1 p.2.2.2
  calc
    _ = ∑ p ∈ t, f (injectWord p) := by
      symm
      refine sum_bij (fun p _ => injectWord p) ?_ ?_ ?_ ?_
      · intro p hp
        exact mem_filter.mpr ⟨mem_univ _, wordWeight_twoWord (mem_filter.mp hp).2.ne _ _⟩
      · rintro ⟨i,j,a,b⟩ hi ⟨k,l,c,d⟩ hk he
        obtain ⟨rfl,rfl,rfl,rfl⟩ :=
          twoWord_injective (mem_filter.mp hi).2 (mem_filter.mp hk).2 he
        rfl
      · intro w hw
        obtain ⟨i,j,a,b,hij,he⟩ := twoWord_reconstruct w (mem_filter.mp hw).2
        exact ⟨(i,j,a,b),mem_filter.mpr ⟨mem_univ _,hij⟩,he⟩
      · intro p _
        rfl
    _ = _ := by
      simp only [t, sum_filter, T, Fintype.sum_prod_type, injectWord]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      split_ifs <;> simp

end TwoA27
