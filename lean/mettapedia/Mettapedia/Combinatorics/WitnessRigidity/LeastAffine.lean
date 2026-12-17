import Mettapedia.Combinatorics.WitnessRigidity.ProbeEquations

/-!
# A least set of coefficient queries for affine equations

Knowing the leading term, one needs just the two lower grids
and all exchanges of the indicated radius. Every individual
index is forced, including the zero answers.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}

theorem top_iff : T ∈ layers D r 0 ↔ ∃ k, 1 ≤ k ∧ k ≤ r ∧ T ∈ grid D k k := by
  rw [layers_mem]
  constructor
  · rintro ⟨ne,a,b,c⟩
    have d := card_sdiff_comm (show D.card = T.card by omega)
    have n : ¬ D ⊆ T := fun s => ne (eq_of_subset_of_card_le s b).symm
    have pos := card_pos.mpr (sdiff_nonempty.mpr n)
    exact ⟨_,pos,a,grid_mem.mpr ⟨rfl,d.symm⟩⟩
  rintro ⟨k,p,b,m⟩
  obtain ⟨a,t⟩ := grid_mem.mp m
  have v := sizes D T
  have n : T ≠ D := fun he => missing t p he.subset
  exact ⟨n,by omega,by omega,by omega⟩

theorem affine_iff (pos : 2 ≤ r) :
    T ∈ affine_probes D r ↔ T ∈ layers D r 0 ∨ T ∈ grid D 1 0 ∨ T ∈ grid D 2 1 := by
  rw [affine_probes,mem_union,requested,mem_union,mem_union,mem_union,top_iff]
  constructor
  · rintro (a|((b|c)|(d|e)))
    · exact .inl a
    · exact .inr (.inl b)
    · exact .inl ⟨1,by decide,by omega,c⟩
    · exact .inr (.inr d)
    exact .inl ⟨2,by decide,pos,e⟩
  rintro (a|b|c)
  · exact .inl a
  · exact .inr (.inl (.inl b))
  exact .inr (.inr (.inl c))

theorem first_omission (h : T ∈ grid D 1 0) : Instance D (swapped D T) := by
  have m : T ∈ grid D 1 0 ∪ grid D 1 1 := mem_union_left _ h
  exact swapped_instance (mem_union_left _ m) (by rw [single m]; omega)

theorem required_equation (h : T ∈ affine_probes D r) (pos : 2 ≤ r) :
    ∃ f g : Finset ι → F, Sparse D r f ∧ Sparse D r g ∧
      coefficient f D = 1 ∧ coefficient g D = 1 ∧ ¬ Equations f g ∧
      ∀ S, T ≠ S → coefficient f S = coefficient g S := by
  have ref (n : ¬D ⊆ T) :
      coefficient (swapped D T) D = 1 ∧ ¬ Equations (monomial F D) (swapped D T) := by
    have ne : T ≠ D := fun u => n u.symm.subset
    exact ⟨by simp [invisible D ne,coefficient_monomial],different_pin n⟩
  have start := instance_sparse (minimum_instance D) pos
  have c := (minimum_restricted D).2.1
  rcases (affine_iff pos).mp h with t|t|t
  · obtain ⟨k,a,b,u⟩ := top_iff.mp t
    have d := swap_sparse u a b
    obtain ⟨e,f⟩ := ref (missing (grid_mem.mp u).1 a)
    exact ⟨_,_,start,d,c,e,f,fun _ n => (invisible D n).symm⟩
  · have d := instance_sparse (first_omission t) pos
    obtain ⟨e,f⟩ := ref (missing (grid_mem.mp t).1 (by decide))
    exact ⟨_,_,start,d,c,e,f,fun _ n => (invisible D n).symm⟩
  obtain ⟨i,l,ne,e⟩ := card_eq_two.mp (grid_mem.mp t).1
  obtain ⟨a,b,c₁,c₂⟩ := mixed_sparse t e pos
  exact ⟨_,_,a,b,c₁,c₂,opposite_diagonals e ne,
    fun S n => by simp [coefficient_sub,coefficient_monomial,n]⟩

theorem least_affine (Q : Finset (Finset ι)) (pos : 2 ≤ r) :
    (∀ f g, Sparse D r f → Sparse D r g → coefficient f D = coefficient g D →
      (∀ T ∈ Q, coefficient f T = coefficient g T) → Equations f g) ↔ affine_probes D r ⊆ Q := by
  constructor
  · intro test T h
    obtain ⟨f,g,p,q,c,d,n,e⟩ := required_equation h pos
    by_contra no
    exact n (test _ _ p q (c.trans d.symm) fun S a => e S (fun u => no (u.symm ▸ a)))
  exact fun sub _ _ p q c h => affine_recovery p q pos c fun T a => h T (sub a)

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
