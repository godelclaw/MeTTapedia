import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceMinimum

/-!
# Recovering one upper sum from a minimum-degree probe
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

variable {w : Finset V → R}

def doubled (u t : Finset V) : V →₀ ℕ :=
  Finsupp.onFinset t (fun i => if i ∈ t then if i ∈ u then 2 else 1 else 0)
    (fun _ h => Classical.byContradiction (fun hn => h (ite_eq_right hn)))

omit [Fintype V] in
theorem support_doubled (u t : Finset V) : (doubled u t).support = t := by
  ext i
  rw [Finsupp.mem_support_iff]
  change (if i ∈ t then if i ∈ u then (2 : ℕ) else 1 else 0) ≠ 0 ↔ _
  split_ifs <;> simp_all

omit [Fintype V] in
theorem repeats_doubled (h : u ⊆ t) : repeats (doubled u t) = u := by
  ext i
  rw [repeats,support_doubled,mem_filter]
  change i ∈ t ∧ 1 < (if i ∈ t then if i ∈ u then (2 : ℕ) else 1 else 0) ↔ _
  split_ifs <;> simp_all
  exact fun hi => by have := h hi; contradiction

omit [Fintype V] in
theorem excess (d : V →₀ ℕ) (s : Finset V) (hs : ¬ repeats d ⊆ s) :
    d.support.card < ∑ i ∈ d.support, power s d i := by
  obtain ⟨i,hi,hn⟩ := not_subset.mp hs
  obtain ⟨hd,hg⟩ := mem_filter.mp hi
  have hh : (∑ _ ∈ d.support, (1 : ℕ)) < ∑ i ∈ d.support, power s d i := by
    refine sum_lt_sum (fun j hj => Nat.one_le_iff_ne_zero.mpr (power_pos s hj)) ?_
    exact ⟨i,hd,by rwa [power,ite_eq_right hn]⟩
  simpa using hh

omit [Fintype V] in
theorem detects (d : V →₀ ℕ) (s : Finset V) (a : R) :
    homogeneousComponent d.support.card (reduce s (monomial d a)) =
      if repeats d ⊆ s then C a * ∏ i ∈ d.support, X i else 0 := by
  rw [reduce_term]
  split
  · rename_i h
    have he : term s d a = term d.support d a := by
      rw [locality _ _ s,locality _ _ d.support,inter_eq_right.mpr h,
        inter_eq_right.mpr (show repeats d ⊆ d.support from filter_subset _ _)]
    rw [he,part_term _ _ _ Subset.rfl,ite_eq_left rfl]
  rename_i h
  rw [homogeneousComponent_of_mem (term_homogeneous d a s),ite_eq_right (excess d s h).ne]

theorem probe (d : V →₀ ℕ) (w : Finset V → R) :
    eval (fun _ => 1)
      (homogeneousComponent d.support.card (layer w (monomial d 1))) =
      ∑ t ∈ supersets (repeats d), w t := by
  rw [layer,map_sum,map_sum,supersets,sum_filter]
  apply sum_congr rfl
  intro t _
  rw [map_smul,detects,smul_eq_C_mul,map_mul,eval_C]
  split <;> simp

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
