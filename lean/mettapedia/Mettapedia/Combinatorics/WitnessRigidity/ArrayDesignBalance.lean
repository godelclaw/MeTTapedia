import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignGraph

/-!
# Uniform occurrence counts for all subsets of the template
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}
variable {E : Finset (I × I)}
variable {G : Type} [Fintype J] [Fintype G]


structure Copies (S : Finset I) (E : Finset (I × I)) (l : ℕ) (P : J → I → G) : Prop where
  inj : ∀ t, Set.InjOn (P t) S
  roles : ∀ U ⊆ S, ∀ x, (univ.filter fun t => x ∈ U.image (P t)).card = U.card*l
  covers : ∀ x y, x ≠ y → ∃ t i j, (i,j) ∈ E ∧
    ((P t i = x ∧ P t j = y) ∨ (P t i = y ∧ P t j = x))

def place (f : I → F) (z : F) (t : F × Fin l) (i : I) := t.1 + z^t.2.val*f i

omit [Fintype F] in
theorem place_inj {f : I → F} (hf : Set.InjOn f S) (ha : a ≠ 0) (t : F × Fin l) :
    Set.InjOn (place f a t) S := by
  intro i hi j hj hh
  exact hf hi hj (mul_left_cancel₀ (pow_ne_zero _ ha) (add_left_cancel hh))

theorem place_roles {f : I → F} (hf : Set.InjOn f S)
    (ha : a ≠ 0) (x : F) (l : ℕ) :
    (univ.filter fun t : F × Fin l => x ∈ S.image (place f a t)).card = S.card*l := by
  let g := fun p : I × Fin l => (x-a^p.2.val*f p.1,p.2)
  have he : (univ.filter fun t : F × Fin l => x ∈ S.image (place f a t)) =
      (S ×ˢ univ).image g := by
    ext t
    rcases t with ⟨b,k⟩
    simp only [mem_filter,mem_univ,true_and,mem_image,mem_product,and_true]
    constructor
    · rintro ⟨i,hi,hh⟩
      exact ⟨(i,k),hi,Prod.ext (sub_eq_of_eq_add hh.symm) rfl⟩
    · rintro ⟨⟨i,j⟩,hi,hh⟩
      simp only [g,Prod.mk.injEq] at hh
      obtain ⟨rfl,rfl⟩ := hh
      exact ⟨i,hi,sub_add_cancel _ _⟩
  rw [he,card_image_of_injOn,card_product,card_univ,Fintype.card_fin]
  rintro ⟨i,k⟩ hi ⟨j,r⟩ hj hh
  simp only [g,Prod.mk.injEq] at hh
  obtain ⟨hh,rfl⟩ := hh
  exact Prod.ext (hf (mem_product.mp hi).1 (mem_product.mp hj).1
    (mul_left_cancel₀ (pow_ne_zero _ ha) (sub_right_injective hh))) rfl

omit [Fintype F] in
theorem translate {f : I → F} (k : Fin l) {i j : I}
    (h : y-x = a^k.val * (f j - f i)) :
    ∃ t : F × Fin l, place f a t i = x ∧ place f a t j = y := by
  refine ⟨(x-a^k.val*f i,k),sub_add_cancel _ _,?_⟩
  simp only [place]
  rw [mul_sub] at h
  linear_combination -h

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
