import Mettapedia.Combinatorics.WitnessRigidity.PercentExchange

/-!
# Which edges must be emptied in a partner cylinder?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass RereadGap
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B}
variable {u v : J → I} {r : ℕ} {t : ℝ}

variable [Fintype J]

def common (L : Reader I A) (R : Reader I B) (a : A) (b : B) (u : J → I) :=
  univ.filter fun j => u j ∈ L.reads a ∧ u j ∈ R.reads b

def marks (L : Reader I A) (R : Reader I B) (a : A) (b : B) (u v : J → I) :=
  univ.filter fun j => v j ∈ L.reads a ∨ u j ∈ R.reads b

/-- Only the pairs in the relation need a representative with no
occupancy on shared edges. A mixed pair need not be in the relation. -/
structure Guard (L : Reader I A) (R : Reader I B) (E : A → B → Prop)
    (u v : J → I) (r : ℕ) : Prop where
  left : ∀ ⦃a b⦄, E a b → (common L R a b u).card ≤ r
  right : ∀ ⦃a b⦄, E a b → (common L R a b v).card ≤ r
  empty : ∀ ⦃a b⦄, E a b → ∃ z, Fits L a z ∧ Fits R b z ∧
    ∀ j ∈ common L R a b u ∪ common L R a b v, z (u j) = false ∧ z (v j) = false

variable (ha : Matching edge L R (p x) (s x) u v)
variable (hg : Guard L R E u v r) (hc : Cross E p s x y)
include ha hg hc

theorem marked_count : (marks L R (p y) (s y) u v).card ≤ 2*r := by
  have hh : marks L R (p y) (s y) u v ⊆
      common L R (p x) (s y) u ∪ common L R (p y) (s x) v := by
    intro j hj
    rcases (mem_filter.mp hj).2 with hl|hr
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hl,ha.right _⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ha.left _,hr⟩)
  rw [two_mul]
  exact (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add (hg.left hc.1) (hg.right hc.2)))

theorem observed_empty (hx : Paired L R p s x) (hy : Paired L R p s y)
    (h₀ : ∀ j, x (u j) = false ∧ x (v j) = false) :
    ∀ i ∈ endsOf u v (marks L R (p y) (s y) u v),
      i ∈ L.reads (p y) ∪ R.reads (s y) → y i = false := by
  obtain ⟨z,hxL,hyR,hz⟩ := hg.empty hc.1
  obtain ⟨w,hyL,hxR,hw⟩ := hg.empty hc.2
  have hl (j) (hj : u j ∈ R.reads (s y)) : y (u j) = false :=
    (hyR.agrees hy.2 _ hj).trans ((hx.1.agrees hxL _ (ha.left j)).trans (h₀ j).1)
  have hr (j) (hj : v j ∈ L.reads (p y)) : y (v j) = false :=
    (hyL.agrees hy.1 _ hj).trans ((hx.2.agrees hxR _ (ha.right j)).trans (h₀ j).2)
  intro i hi h
  obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
  simp only [mem_insert,mem_singleton] at hij
  rcases hij with rfl|rfl
  · rcases (mem_filter.mp hj).2 with hv|hu
    · rcases mem_union.mp h with hu|hu
      · exact (hyL.agrees hy.1 _ hu).trans
          (hw j (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hv,ha.right j⟩))).1
      · exact hl j hu
    · exact hl j hu
  · rcases (mem_filter.mp hj).2 with hv|hu
    · exact hr j hv
    · rcases mem_union.mp h with hv|hv
      · exact hr j hv
      · exact (hyR.agrees hy.2 _ hv).trans
          (hz j (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ha.left j,hu⟩))).2

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
