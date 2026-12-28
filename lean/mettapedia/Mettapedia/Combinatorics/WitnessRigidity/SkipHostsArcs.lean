import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsWiring

/-!
# Counting distinct simple edges and edges incident to a set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


variable [Fintype V] {σ : Wiring V} {U : Finset (Vertex V)} {s k : ℕ}

def arc (σ : Wiring V) (p : Slot V) : Vertex V × Vertex V :=
  (.inl p.1,.inr (σ p).1)

def internal (σ : Wiring V) (U : Finset (Vertex V)) :=
  (slots U.toLeft).filter fun p => σ p ∈ slots U.toRight

omit [Fintype V] in
theorem internal_iff {p : Slot V} :
    p ∈ internal σ U ↔ Sum.inl p.1 ∈ U ∧ Sum.inr (σ p).1 ∈ U := by
  simp [internal,slots]

theorem internal_edges (σ : Wiring V) (U : Finset (Vertex V)) :
    countTo (adj σ) U U ≤ 2 * (internal σ U).card := by
  let T := (internal σ U).image (arc σ)
  have he : between (adj σ) U U ⊆ T ∪ T.image Prod.swap := by
    rintro ⟨i,j⟩ hp
    obtain ⟨hg,hi,hj⟩ := mem_between.mp hp
    cases i <;> cases j <;> simp only [adj] at hg
    next v w =>
      obtain ⟨k,rfl⟩ := hg
      exact mem_union_left _ (mem_image.mpr
        ⟨(v,k),internal_iff.mpr ⟨hi,hj⟩,rfl⟩)
    next w v =>
      obtain ⟨k,rfl⟩ := hg
      exact mem_union_right _ (mem_image.mpr
        ⟨arc σ (v,k),mem_image.mpr ⟨(v,k),internal_iff.mpr ⟨hj,hi⟩,rfl⟩,rfl⟩)
  rw [two_mul]
  exact (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_image_le.trans card_image_le)))

theorem dense_arcs (σ : Wiring V) :
    2 * (univ.image (arc σ)).card ≤ (arcs (adj σ)).card := by
  let T := univ.image (arc σ)
  have hd : Disjoint T (T.image Prod.swap) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨q,ht,rfl⟩ := mem_image.mp hq
    obtain ⟨r,_,rfl⟩ := mem_image.mp ht
    obtain ⟨s,_,he⟩ := mem_image.mp hp
    simp [arc] at he
  have hh : T ∪ T.image Prod.swap ⊆ arcs (adj σ) := by
    intro p hp
    rcases mem_union.mp hp with hu|hv
    · obtain ⟨⟨v,j⟩,_,rfl⟩ := mem_image.mp hu
      exact mem_arcs.mpr ⟨j,rfl⟩
    · obtain ⟨q,ht,rfl⟩ := mem_image.mp hv
      obtain ⟨⟨v,j⟩,_,rfl⟩ := mem_image.mp ht
      exact mem_arcs.mpr ⟨j,rfl⟩
  have hl := card_le_card hh
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,← two_mul] at hl
  exact hl

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
