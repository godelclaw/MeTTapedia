import Mettapedia.Combinatorics.WitnessRigidity.PeirceProduct

/-!
# Counting the outputs of a refined observation

A lower bound per old output can be supplemented by a bonus on a
subpopulation. The two populations may use different representatives
of the same old output.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Flag
open Finset Module
open scoped Classical

section
variable {X Y Z : Type*} {A B : Finset X} {g : X → Z} {f : X → Y}

def Refines (g : X → Z) (f : X → Y) : Prop :=
  ∀ x y, g x = g y → f x = f y

def children (A : Finset X) (f : X → Y) (g : X → Z) (y : Y) :=
  (A.filter fun x => f x = y).image g

theorem Refines.count (h : Refines g f) (A : Finset X) :
    ∑ y ∈ A.image f, #(children A f g y) = #(A.image g) := by
  rw [← card_sigma]
  apply card_bij (fun p _ => p.2)
  · rintro ⟨y,z⟩ i
    obtain ⟨x,j,rfl⟩ := mem_image.mp (mem_sigma.mp i).2
    exact mem_image_of_mem _ (mem_filter.mp j).1
  · rintro ⟨y,z⟩ i ⟨y',z'⟩ j r
    change z = z' at r
    subst z'
    obtain ⟨x,l,p⟩ := mem_image.mp (mem_sigma.mp i).2
    obtain ⟨u,k,q⟩ := mem_image.mp (mem_sigma.mp j).2
    have t := (mem_filter.mp l).2.symm.trans ((h _ _ (p.trans q.symm)).trans
      (mem_filter.mp k).2)
    change y = y' at t
    subst y'
    rfl
  intro z i
  obtain ⟨x,j,rfl⟩ := mem_image.mp i
  exact ⟨⟨f x,g x⟩,mem_sigma.mpr ⟨mem_image_of_mem _ j,
    mem_image_of_mem _ (mem_filter.mpr ⟨j,rfl⟩)⟩,rfl⟩

theorem Refines.uniform (h : Refines g f) {b : ℕ}
    (lift : ∀ x ∈ A, b ≤ #(children A f g (f x))) :
    #(A.image f) * b ≤ #(A.image g) := by
  rw [← h.count A,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y i
  obtain ⟨x,j,rfl⟩ := mem_image.mp i
  exact lift x j

theorem Refines.bonus (h : Refines g f) (u : B ⊆ A) {b : ℕ}
    (lift : ∀ x ∈ B, 1 + b ≤ #(children A f g (f x))) :
    #(A.image f) + #(B.image f) * b ≤ #(A.image g) := by
  have t : ∑ y ∈ A.image f, (1 + if y ∈ B.image f then b else 0) =
      #(A.image f) + #(B.image f) * b := by
    rw [sum_add_distrib,← sum_filter,show (A.image f).filter (· ∈ B.image f) =
      B.image f by ext y; simp only [mem_filter,and_iff_right_iff_imp]; exact fun j => image_mono f u j]
    simp
  rw [← h.count A,← t]
  apply sum_le_sum
  intro y i
  split_ifs with j
  · obtain ⟨x,k,rfl⟩ := mem_image.mp j
    exact lift x k
  obtain ⟨x,k,rfl⟩ := mem_image.mp i
  exact card_pos.mpr ⟨g x,mem_image_of_mem _ (mem_filter.mpr ⟨k,rfl⟩)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Flag
