import Mettapedia.Combinatorics.WitnessRigidity.PeirceProduct

/-!
# Singular multipliers in the absence of a splitting idempotent
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Peirce
open Finset Module
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {P : V →ₗ[K] V →ₗ[K] V} {S : Submodule K V} {x y e : V}

def Whole (P : V →ₗ[K] V →ₗ[K] V) (S : Submodule K V) : Prop :=
  ∀ a ∈ S, P a a = a → a ≠ 0 → ∀ b ∈ S, P a b = b

def Singular (P : V →ₗ[K] V →ₗ[K] V) (S : Submodule K V) (a : V) : Prop :=
  ∃ b ∈ S, b ≠ 0 ∧ P a b = 0

def Identity (P : V →ₗ[K] V →ₗ[K] V) (S : Submodule K V) (e : V) : Prop :=
  e ∈ S ∧ ∀ b ∈ S, P e b = b

theorem regular_inj (r : ¬Singular P S e) (a : x ∈ S) (b : y ∈ S)
    (u : P e x = P e y) : x = y := by
  by_contra v
  exact r ⟨_,S.sub_mem a b,sub_ne_zero.mpr v,by rw [map_sub,u,sub_self]⟩

variable [Fintype V]

theorem regular_surj (c : Closed P S) (i : e ∈ S) (r : ¬Singular P S e)
    (a : x ∈ S) : ∃ v ∈ S, P e v = x := by
  have sub : (points S).image (P e) ⊆ points S := by
    intro b t
    obtain ⟨z,j,rfl⟩ := mem_image.mp t
    exact mem_points.mpr (c i (mem_points.mp j))
  have eq := eq_of_subset_of_card_le sub (card_image_iff.mpr (fun _ p _ q =>
    regular_inj r (mem_points.mp p) (mem_points.mp q))).ge
  obtain ⟨b,j,k⟩ := mem_image.mp (show x ∈ (points S).image (P e) by rw [eq]; exact mem_points.mpr a)
  exact ⟨b,mem_points.mp j,k⟩

theorem Laws.singular_sub (h : Laws P) (c : Closed P S) (w : Whole P S)
    (i : x ∈ S) (j : y ∈ S) (a : Singular P S x) (b : Singular P S y) :
    Singular P S (x-y) := by
  by_contra n
  obtain ⟨u,p,r,g⟩ := a
  obtain ⟨v,q,s,t⟩ := b
  obtain ⟨d,k,f⟩ := regular_surj c (S.sub_mem i j) n i
  have l : P d v = v := by
    apply regular_inj n (c k q) q
    rw [← h.assoc,f,map_sub,LinearMap.sub_apply,t,sub_zero]
  have m : P d u = 0 := by
    apply regular_inj n (c k p) S.zero_mem
    rw [← h.assoc,f,g,map_zero]
  obtain ⟨z,o,yz,dv,du⟩ := h.preserve c k l m
  have nz : z ≠ 0 := by
    rintro rfl
    simp at dv
    exact s dv.symm
  exact r ((w z o yz nz u p).symm.trans du)

theorem Laws.alternative (h : Laws P) (c : Closed P S) (w : Whole P S) :
    Set.InjOn (value P) (S : Set V) ∨ ∃ e, Identity P S e ∧ e ≠ 0 := by
  by_cases q : ∃ a ∈ S, P a a = a ∧ a ≠ 0
  · obtain ⟨a,i,j,k⟩ := q
    exact Or.inr ⟨a,⟨i,w _ i j k⟩,k⟩
  left
  intro a i b j u
  by_contra n
  have t : P (-(a+b)) (a-b) = a-b := by
    simp only [map_neg,neg_add,LinearMap.neg_apply,map_add,map_sub,LinearMap.add_apply,h.swap b a]
    unfold value at u
    linear_combination (norm := abel) -u
  obtain ⟨z,r,s,l,_⟩ := h.preserve c (S.neg_mem (S.add_mem i j)) t (map_zero _)
  apply q
  refine ⟨z,r,s,?_⟩
  rintro rfl
  simp at l
  exact n (sub_eq_zero.mp l.symm)

end Mettapedia.Combinatorics.WitnessRigidity.Peirce
