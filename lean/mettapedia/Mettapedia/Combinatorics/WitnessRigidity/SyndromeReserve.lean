import Mettapedia.Combinatorics.WitnessRigidity.SyndromeBlocks

/-!
# Reserving at most two coordinates per ternary constraint

One attainable target suffices, even if the predicate of the syndrome
is arbitrary. The complement of a top monomial of that target's
indicator extends freely. It supplies all the common completions
needed for the simultaneous literal reduction.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Syndrome

open Module

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module F V]
  {c : ι → V} {d : ι → F} {Y T U A B S x y : Finset ι} {i j : ι}
variable {M : Finset (Finset ι)} {b : F}
variable [Fintype ι] [Module.Finite F V]

theorem pivot_full {f : Finset ι → F} (p : Pivot f Y) : Full (models f) Y := by
  intro y hy
  obtain ⟨z,hz⟩ := p.nonempty hy
  obtain ⟨nz,eq⟩ := mem_cell.mp hz
  exact ⟨z,mem_filter.mpr ⟨mem_univ _,nz⟩,eq⟩

/-- A single ternary syndrome has an indicator of degree at most twice
the dimension, even if its columns span only a proper subspace. -/
theorem one_target (c : ι → V) (Y : Finset ι) (v : V) :
    ∃ f : Finset ι → F, DegreeLE f (2 * finrank F V) ∧
      ∀ x, f x ≠ 0 ↔ total c (x ∩ Y) = v := by
  let e := (finBasis F V).equivFun
  let a := fun j i => if i ∈ Y then e (c i) j else 0
  refine ⟨system a (e v),by simpa using system_degree a (e v),?_⟩
  intro x
  have eq (j) : ∑ i ∈ x, a j i = e (total c (x ∩ Y)) j := by
    unfold a total
    rw [sum_ite_mem, map_sum, Finset.sum_apply]
  simp only [system,eq]
  split
  · rename_i h
    simp [e.injective (funext h)]
  rename_i h
  exact iff_of_false (by simp) (fun u => h (by rw [u]; simp))

theorem reserve (c : ι → V) (Y x : Finset ι) :
    ∃ T ⊆ Y, Y.card ≤ T.card + 2 * finrank F V ∧
      ∀ t ⊆ T, ∃ y ⊆ Y, total c y = total c (x ∩ Y) ∧ y ∩ T = t := by
  obtain ⟨f,deg,support⟩ := one_target c Y (total c (x ∩ Y))
  obtain ⟨P,p⟩ := exists_pivot ⟨x,(twist_ne f x).mpr ((support x).mpr rfl)⟩
  have le := p.le (degree_iff.mp deg)
  have := card_union_add_card_inter P Y
  have := card_le_univ (P ∪ Y)
  refine ⟨P ∩ Y,inter_subset_right,by omega,?_⟩
  intro t ht
  obtain ⟨z,hz,g⟩ := (pivot_full p).sub inter_subset_left t ht
  exact ⟨z ∩ Y,inter_subset_right,(support z).mp ((twist_ne f z).mp (mem_filter.mp hz).2),
    by rw [inter_assoc,inter_eq_right.mpr inter_subset_right,g]⟩

theorem Saturated.reserve (h : Saturated M S Y c) (s : Y ⊆ S) (m : M.Nonempty) :
    ∃ T ⊆ Y, Y.card ≤ T.card + 2 * finrank F V ∧ Full M T := by
  obtain ⟨x,hx⟩ := m
  obtain ⟨T,sub,sz,f⟩ := Syndrome.reserve c Y x
  refine ⟨T,sub,sz,?_⟩
  intro t ht
  obtain ⟨y,hy,g,e⟩ := f t ht
  obtain ⟨le,k₁,k₂,d⟩ := merge s hy (inter_subset_right (s₁ := x))
  have eq : total c (x ∩ S) = total c (x ∩ (S \ Y) ∪ y) := by
    rw [decompose s,total_union c d,g]
  obtain ⟨z,hz,w⟩ := mem_image.mp (h _ (mem_image_of_mem (fun z => z ∩ S) hx) _ le
    (by rw [k₁,inter_assoc,inter_eq_right.mpr sdiff_subset]) eq)
  change z ∩ S = _ at w
  have u : z ∩ Y = y := by rw [← k₂,← w,inter_assoc,inter_eq_right.mpr s]
  exact ⟨z,hz,by rw [← e,← u,inter_assoc,inter_eq_right.mpr sub]⟩

theorem Saturated.three [DecidableEq V] (h : Saturated M S Y c) (s : Y ⊆ S)
    (out : Outputs M S) :
    ∃ T ⊆ Y, Y.card ≤ T.card + 3 * finrank F V ∧ Reduced M S T c := by
  by_cases m : M.Nonempty
  · obtain ⟨U,sub,k,f⟩ := h.reserve s m
    obtain ⟨T,st,l,r⟩ := (h.sub sub).reduce (sub.trans s) f out
    exact ⟨T,st.trans sub,by omega,r⟩
  rw [not_nonempty_iff_eq_empty.mp m]
  exact ⟨Y,Subset.refl _,by omega,s,by simp,fun _ _ => ⟨false,.inl (by simp [branch])⟩⟩

omit [Fintype ι] in
theorem cardinality (V : Type*) [AddCommGroup V] [Module F V] [Module.Finite F V] [Fintype V] :
    Fintype.card V = 3^finrank F V := by
  rw [Fintype.card_congr (finBasis F V).equivFun.toEquiv,Fintype.card_fun,
    Fintype.card_fin,ZMod.card]

/-- At most 24^r nonempty branches suffice for arbitrary predicates
of r ternary linear sums and any number of Boolean affine outputs. -/
theorem Saturated.compile [DecidableEq V] [Fintype V] (h : Saturated M S S c)
    (out : Outputs M S) :
    ∃ T, Reduced M S T c ∧ (S \ T).card ≤ 3 * finrank F V ∧
      (M.image (key c S T)).card ≤ 24^finrank F V := by
  obtain ⟨T,sub,sz,r⟩ := h.three (Subset.refl _) out
  have bound : (S \ T).card ≤ 3 * finrank F V := by rw [card_sdiff_of_subset sub]; omega
  refine ⟨T,r,bound,(key_count c M S T).trans ?_⟩
  rw [cardinality V,show 24 = (2:ℕ)^3 * 3 by decide,mul_pow,← pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) bound)

end Syndrome

end Mettapedia.Combinatorics.WitnessRigidity
