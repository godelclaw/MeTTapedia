import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignDecomposition

/-!
# Balanced blocks with a clique joined to an independent set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}
variable {G : Type} [Fintype J] {B R : Finset I}


structure Schedule (G J : Type) [Fintype J] (b r l : ℕ) where
  core : J → Finset G
  outer : J → Finset G
  width : ∀ t, (core t).card = b
  depth : ∀ t, (outer t).card = r
  disjoint : ∀ t, Disjoint (core t) (outer t)
  cores : ∀ x, (univ.filter fun t => x ∈ core t).card = b*l
  frequency : ∀ x, (univ.filter fun t => x ∈ outer t).card = r*l
  meets : ∀ x y, x ≠ y → ∃ t,
    (x ∈ core t ∧ y ∈ core t ∪ outer t) ∨ (y ∈ core t ∧ x ∈ core t ∪ outer t)

section
variable [LinearOrder I]

def edges (B R : Finset I) := ((B ×ˢ B).filter fun z => z.1 < z.2) ∪ (B ×ˢ R)

theorem edges_card (hd : Disjoint B R) :
    (edges B R).card = B.card.choose 2 + B.card*R.card := by
  have he : Disjoint ((B ×ˢ B).filter fun z => z.1 < z.2) (B ×ˢ R) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact disjoint_left.mp hd (mem_product.mp (mem_filter.mp hp).1).2 (mem_product.mp hq).2
  rw [edges,card_union_of_disjoint he,card_product_filter_lt,card_product]

theorem edge_mem {i j : I} (h : (i,j) ∈ edges B R) :
    i ∈ B ∧ ((j ∈ B ∧ i < j) ∨ j ∈ R) := by
  rcases mem_union.mp h with hh|hh
  · obtain ⟨hl,hr⟩ := mem_filter.mp hh
    exact ⟨(mem_product.mp hl).1,Or.inl ⟨(mem_product.mp hl).2,hr⟩⟩
  · exact ⟨(mem_product.mp hh).1,Or.inr (mem_product.mp hh).2⟩

theorem edges_simple (hd : Disjoint B R) :
    Simple (B ∪ R) (edges B R) := by
  constructor
  · intro i j h
    obtain ⟨hi,hj⟩ := edge_mem h
    exact ⟨mem_union_left R hi,mem_union.mpr (hj.imp And.left id)⟩
  · intro i j h h'
    obtain ⟨hi,hj⟩ := edge_mem h
    obtain ⟨hj',hi'⟩ := edge_mem h'
    have hlt := (hj.resolve_right (disjoint_left.mp hd hj')).2
    exact hlt.not_ge (hi'.resolve_right (disjoint_left.mp hd hi)).2.le

end

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
