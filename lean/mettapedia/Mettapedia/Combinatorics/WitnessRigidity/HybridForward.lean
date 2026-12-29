import Mettapedia.Combinatorics.WitnessRigidity.HybridMarginal

/-!
# Counting edges in one orientation, including induced subgraphs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
open Finset CrossRead Real Concentration ReadProduct SkipLaw SkipTrace SkipSparse
open scoped Classical BigOperators

noncomputable section

variable {I X J : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {i j : I} {S : Finset I} {F : Finset (I × I)} {s n r l : ℕ}

def inside (G : I → I → Prop) (side : I → Bool) (S : Finset I) :=
  (forward G side).filter fun p => p.1 ∈ S ∧ p.2 ∈ S

theorem internal (hs : ∀ i j, G i j → G j i) (ha : Across G side) (S : Finset I) :
    2 * (inside G side S).card = countTo G S S := by
  let L := inside G side S
  have he : between G S S = L ∪ L.image Prod.swap := by
    ext p
    have hh : p ∈ L.image Prod.swap ↔ p.swap ∈ L := by
      exact ⟨fun h => by obtain ⟨q,hq,rfl⟩ := mem_image.mp h;simpa,
        fun h => mem_image.mpr ⟨p.swap,h,by simp⟩⟩
    rw [mem_between,mem_union,hh]
    simp only [L,inside,mem_filter,mem_forward,Prod.fst_swap,Prod.snd_swap]
    constructor
    · rintro ⟨hg,hi,hj⟩
      have hn := ha _ _ hg
      cases h : side p.1
      · exact Or.inr ⟨⟨hs _ _ hg,by cases e : side p.2 <;> simp_all,rfl⟩,hj,hi⟩
      exact Or.inl ⟨⟨hg,rfl,by cases e : side p.2 <;> simp_all⟩,hi,hj⟩
    rintro (⟨⟨hg,_⟩,hi,hj⟩|⟨⟨hg,_⟩,hi,hj⟩)
    · exact ⟨hg,hi,hj⟩
    exact ⟨hs _ _ hg,hj,hi⟩
  have hd : Disjoint L (L.image Prod.swap) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨q,hqq,rfl⟩ := mem_image.mp hq
    have h1 := (mem_forward.mp (mem_filter.mp hp).1).2.1
    have h2 := (mem_forward.mp (mem_filter.mp hqq).1).2.2
    exact Bool.false_ne_true (h2.symm.trans h1)
  rw [countTo,he,card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,two_mul]

theorem forward_card (hs : ∀ i j, G i j → G j i) (ha : Across G side) :
    2 * (forward G side).card = (arcs G).card := by
  simpa [inside,countTo,between] using internal hs ha univ

theorem internal_bound (hg : Sparse G s) (ha : Across G side) (hc : S.card ≤ 10101*s) :
    40000 * (inside G side S).card ≤ 40002 * S.card := by
  have := internal hg.sym ha S
  have := hg.localBound S hc
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
