import Mettapedia.Combinatorics.WitnessRigidity.ParityProbes

/-!
# The least fixed probes at every dyadic budget

At twice the minimum all top and next-layer coefficients become
necessary. Each further doubling brings in one more full layer.
From the following layer exactly the pure deletions are needed.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {B : ℕ}

theorem shifted_price (lt : T.card < D.card) (out : ¬T ⊆ D)
    (room : D.card ≤ T.card + k + 1)
    (bound : 2^Dᶜ.card + 2^(Dᶜ.card+k) ≤ B) :
    Separates D T B := by
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬D ⊆ T from
    fun h => lt.not_ge (card_le_card h))
  have nt := (mem_sdiff.mp hi).2
  have n : T ≠ D := fun e => out e.subset
  have u : insert i T ≠ D := fun e => out ((subset_insert ..).trans e.subset)
  have t := (monomial_cost F T).mono lt.le
  have l : (insert i T).card ≤ D.card := by rw [card_insert_of_notMem nt]; omega
  have c := (monomial_cost F (insert i T)).mono l
  let f := monomial F D - monomial F (insert i T)
  let g := monomial F D - swapped (insert i T) T
  have a := diff_le (monomial F D) (monomial F (insert i T))
  have b := diff_le (monomial F D) (swapped (insert i T) T)
  have h := swap_volume (insert i T) T
  rw [union_eq_left.mpr (subset_insert ..)] at h
  have v := twice_compl nt
  have e : (insert i T)ᶜ.card ≤ Dᶜ.card + k := by
    have := card_le_univ D
    rw [card_compl,card_compl,card_insert_of_notMem nt]
    omega
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) e
  rw [monomial_weight,monomial_weight] at a
  rw [monomial_weight] at b
  have miss := missing (D := D) (T := T) rfl (card_pos.mpr ⟨i,hi⟩)
  refine ⟨f,g,
    ⟨((monomial_cost F D).sub c).degree,
      by simp [f,coefficient_sub,coefficient_monomial,u],show weight f ≤ _ from by unfold f; omega⟩,
    ⟨((monomial_cost F D).sub (c.sub t)).degree,
      by simp [g,swapped,coefficient_sub,coefficient_monomial,u,n],by unfold g; omega⟩,
    ?_,fun S ne => by simp [f,g,swapped,coefficient_sub,coefficient_monomial,ne]⟩
  intro eq
  have m : T ∈ models g :=
    mem_filter.mpr ⟨mem_univ _,by simp [g,swapped,monomial,miss,insert_subset_iff,nt]⟩
  rw [← eq] at m
  exact (mem_filter.mp m).2 (by simp [f,monomial,miss,insert_subset_iff,nt])

theorem shifted_pair (lt : T.card < D.card) (out : ¬T ⊆ D)
    (room : D.card ≤ T.card + k) :
    Separates D T (2^(Dᶜ.card+k)) := by
  apply shifted_price (k := k-1) lt out (by omega)
  have := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Dᶜ.card ≤ Dᶜ.card+(k-1) by omega)
  rw [show Dᶜ.card+k = Dᶜ.card+(k-1)+1 by omega,pow_succ]
  omega

theorem top_pair (ne : T ≠ D) (eq : T.card = D.card) (pos : 1 ≤ k) :
    Separates D T (2^(Dᶜ.card+k)) := by
  have ns : ¬ D ⊆ T := fun s => ne (eq_of_subset_of_card_le s eq.le).symm
  have w := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Dᶜ.card+1 ≤ Dᶜ.card+k by omega)
  rw [pow_succ] at w
  have u := swap_volume D T
  rw [show Tᶜ.card = Dᶜ.card by rw [card_compl,card_compl,eq]] at u
  refine ⟨monomial F D,swapped D T,
    ⟨(minimum_instance D).degree,(minimum_restricted D).2.1,by rw [monomial_weight]; omega⟩,
    ⟨((monomial_cost F D).sub ((monomial_cost F T).mono eq.le)).degree,
      by simp [invisible D ne,coefficient_monomial],by omega⟩,?_,fun _ l => (invisible D l).symm⟩
  intro e
  have mt : T ∈ models (swapped D T) :=
    mem_filter.mpr ⟨mem_univ _,by simp [swapped,monomial,ns]⟩
  rw [← e] at mt
  exact (mem_filter.mp mt).2 (by simp [monomial,ns])

theorem dyadic_needed (h : T ∈ dyadic D k) (pos : 1 ≤ k) :
    Separates D T (2^(Dᶜ.card+k)) := by
  have pure (s : T ⊆ D) (n : T ≠ D) (l : D.card ≤ T.card+k+1) :
      Separates D T (2^(Dᶜ.card+k)) := by
    apply striped_pair s n
    rw [← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    rw [card_compl,card_compl]
    have := card_le_univ D
    omega
  rcases mem_union.mp h with u|u
  · obtain ⟨n,_,a,b⟩ := layers_mem.mp u
    rcases a.eq_or_lt with same|lt
    · exact top_pair n same pos
    by_cases sub : T ⊆ D
    · exact pure sub n (by omega)
    exact shifted_pair lt sub b
  obtain ⟨a,b⟩ := grid_mem.mp u
  have s := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp b)
  have n : T ≠ D := fun eq => missing a (by omega) eq.symm.subset
  exact pure s n (by have := sizes D T; omega)

theorem least_dyadic (D : Finset ι) (pos : 1 ≤ k) :
    Least D (2^(Dᶜ.card+k)) (dyadic D k) := by
  refine ⟨?_,fun _ h => dyadic_needed h pos⟩
  intro f g p q ne lead w v e
  exact dyadic_recovery p q ne lead (by rw [← Nat.add_assoc,pow_succ]; omega) e

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
