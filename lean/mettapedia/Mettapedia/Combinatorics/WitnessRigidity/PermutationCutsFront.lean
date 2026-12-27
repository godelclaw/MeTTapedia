import Mettapedia.Combinatorics.WitnessRigidity.PermutationCutsBinomial

/-!
# A matching of adjacent pairs suffices in any field
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
open Finset CutChain
open scoped Classical

variable {K I T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype T]

noncomputable section

variable {n : ℕ} {F : (Fin n → Fin n) → K} {c : T → K} {a : T → Fin n → Fin n → K}

theorem front_card {i : ℕ} (h : i ≤ n) : (front n i).card = i := by
  rcases h.eq_or_lt with e|e
  · subst i
    have d : front n n = univ := by ext j; simp [front]
    rw [d,card_fin]
  have d : front n i = Iio (⟨i,e⟩ : Fin n) := by
    ext x
    simp [front,Fin.lt_def]
  rw [d,Fin.card_Iio]

theorem front_mono {i j : ℕ} (h : i ≤ j) : front n i ⊆ front n j := by
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp ht).2 h⟩

theorem front_pair {i : ℕ} (h : i < n/2) :
    (front n (2*(i+1)) \ front n (2*i)).card = 2 := by
  rw [card_sdiff_of_subset (front_mono (by omega)),front_card (by omega),front_card (by omega)]
  omega

theorem paired_bound (h : Supported F) (e : Represents F c a) (pos : n ≠ 0)
    (exc : ∀ i < n/2, Excludes F (front n (2*(i+1)) \ front n (2*i))) :
    2^(n-1) ≤ Fintype.card T := by
  have p : Fintype.card (Fin n) = n-1+1 := by rw [Fintype.card_fin]; omega
  apply perfect h e (fun i => front n (2*i)) p
  · intro i b
    exact front_card (by omega)
  · intro i _
    exact front_mono (by omega)
  exact fun i z => exc i (by omega)

theorem exchange_bound (h : Supported F) (e : Represents F c a) (pos : n ≠ 0)
    (swap : ∀ i j, i ≠ j → ∃ r : K, ∀ x, F x = r * F (x ∘ Equiv.swap i j)) :
    2^(n-1) ≤ Fintype.card T := by
  apply paired_bound h e pos
  intro i hi
  refine pair_excludes (front_pair hi).ge (fun x z => ?_) swap
  by_contra b
  exact z ((h x).mp b).1

end

end Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
