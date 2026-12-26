import Mettapedia.Combinatorics.WitnessRigidity.CubeVariationBits

/-!
# Attainment and equivalence

Every binary list of weights realizes the lower bound. Equivalently a
budget permits some injective observation at the minimum squared cost
precisely when its weights are a permutation of the binary list.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
open Finset


variable {A : Type*} [DecidableEq A] {s : Finset A} {a : A}
  {f : Finset A → ℤ} {w : A → ℤ}

omit [DecidableEq A] in
theorem Dyadic.positive (h : Dyadic w s) (i : A) (hi : i ∈ s) : 0 < w i := by
  have v := mem_image_of_mem w hi
  rw [h] at v
  obtain ⟨j,_,e⟩ := mem_image.mp v
  rw [← e]
  positivity

omit [DecidableEq A] in
theorem Dyadic.exact (h : Dyadic w s) : excess w s = 0 := by
  have series (n : ℕ) : 3 * (∑ i ∈ range n, ((2 : ℤ)^i)^2) = 4^n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← pow_mul, mul_comm n 2, pow_mul, pow_succ (4 : ℤ)]
      norm_num
      linarith only [ih]
  have ix : Set.InjOn w s := by
    apply card_image_iff.mp
    rw [h, card_image_of_injective _ (pow_right_strictMono₀ (by decide : (1 : ℤ) < 2)).injective,
      card_range]
  have z : ∑ i ∈ s, w i ^ 2 = ∑ i ∈ range s.card, ((2 : ℤ)^i)^2 := by
    rw [← sum_image (f := fun x : ℤ => x ^ 2) ix, h,
      sum_image (pow_right_strictMono₀ (by decide : (1 : ℤ) < 2)).injective.injOn]
  rw [excess, z, series, sub_self]

theorem Dyadic.complete (h : Dyadic w s) (j : ℕ) (hj : j ≤ s.card) (x : ℤ)
    (lo : 0 ≤ x) (hi : x < 2 ^ j) : ∃ t ⊆ s, cost w t = x := by
  induction j generalizing x with
  | zero =>
    rw [pow_zero] at hi
    exact ⟨∅,empty_subset _,by simp [cost, show x = 0 by omega]⟩
  | succ j ih =>
    have lt : j < s.card := hj
    by_cases small : x < 2 ^ j
    · exact ih lt.le _ lo small
    rw [pow_succ] at hi
    obtain ⟨t,ht,eq⟩ := ih lt.le (x - 2 ^ j) (by omega) (by omega)
    have mem : (2 : ℤ)^j ∈ s.image w := by
      rw [h]
      exact mem_image_of_mem (fun i => (2 : ℤ)^i) (mem_range.mpr lt)
    obtain ⟨i,his,e⟩ := mem_image.mp mem
    have out : i ∉ t := by
      intro hit
      have u : w i ≤ cost w t :=
        single_le_sum (fun j hj => (h.positive j (ht hj)).le) hit
      omega
    refine ⟨insert i t,insert_subset_iff.mpr ⟨his,ht⟩,?_⟩
    rw [cost, sum_insert out, e, ← cost, eq]
    ring

theorem Dyadic.distinct (h : Dyadic w s) : Distinct w s := by
  apply card_image_iff.mp
  apply le_antisymm card_image_le
  have sub : Ico (0 : ℤ) (2 ^ s.card) ⊆ s.powerset.image (cost w) := by
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp hx
    obtain ⟨t,ht,e⟩ := h.complete s.card le_rfl _ lo hi
    exact mem_image.mpr ⟨t,mem_powerset.mpr ht,e⟩
  have le := card_le_card sub
  simp only [Int.card_Ico, sub_zero, Int.toNat_le] at le
  rw [card_powerset]
  exact_mod_cast le

theorem optimal_iff : (excess w s = 0 ∧ ∃ g, Bounded g w s ∧ Set.InjOn g s.powerset) ↔
    Dyadic w s := by
  constructor
  · rintro ⟨e,g,h,inj⟩
    exact (rigidity h inj e).1
  · intro h
    exact ⟨h.exact,cost w,cost_bounded (fun i hi => (h.positive i hi).le),h.distinct⟩

end Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
