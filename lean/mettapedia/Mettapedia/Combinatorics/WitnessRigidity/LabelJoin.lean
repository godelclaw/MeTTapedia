import Mettapedia.Combinatorics.WitnessRigidity.LabelEquality

/-!
# Joining reservations after removing a common pool of points
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

variable {S : L → Finset Y} {V : Finset K}

def remove (F : K → Finset Y) (Z : Finset Y) := fun j => F j \ Z

def combine (R S : L → Finset Y) := fun a => R a ∪ (S a \ pool R)

theorem mem_pool {a : L} {y : Y} (h : y ∈ R a) : y ∈ pool R :=
  mem_biUnion.mpr ⟨a,mem_univ _,h⟩

theorem Representatives.merge (hr : Representatives F U d R)
    (hs : Representatives (remove F (pool R)) V d S)
    (hu : J ⊆ U ∪ V) (hc : U.card + V.card ≤ J.card) :
    Representatives F J d (combine R S) := by
  constructor
  · intro a
    exact (card_union_le _ _).trans ((Nat.add_le_add (hr.size a)
      ((card_le_card sdiff_subset).trans (hs.size a))).trans hc)
  · intro a b h
    apply disjoint_left.mpr
    intro y hy hz
    rcases mem_union.mp hy with hx|hx <;> rcases mem_union.mp hz with he|he
    · exact disjoint_left.mp (hr.separate h) hx he
    · exact (mem_sdiff.mp he).2 (mem_pool hx)
    · exact (mem_sdiff.mp hx).2 (mem_pool he)
    · exact disjoint_left.mp (hs.separate h) (mem_sdiff.mp hx).1 (mem_sdiff.mp he).1
  intro j hj a
  rcases mem_union.mp (hu hj) with hi|hi
  · obtain ⟨y,hy,hz,hne⟩ := hr.meets _ hi a
    exact ⟨y,mem_union_left _ hy,hz,hne⟩
  obtain ⟨y,hy,hz,hne⟩ := hs.meets _ hi a
  exact ⟨y,mem_union_right _ (mem_sdiff.mpr ⟨hy,(mem_sdiff.mp hz).2⟩),(mem_sdiff.mp hz).1,hne⟩

theorem Representatives.attach (hr : Representatives F U d R) (hu : U ⊆ J)
    (hs : Representatives (remove F (pool R)) (J \ U) d S) :
    Representatives F J d (combine R S) := by
  have hh : J ⊆ U ∪ (J \ U) := by intro j hj;by_cases h : j ∈ U <;> simp [h,hj]
  exact hr.merge hs hh (by rw [card_sdiff_of_subset hu];have := card_le_card hu;omega)

/-- A single common group of points supplies one occurrence of every name. -/
theorem shared {Z : Finset Y} (hz : Fintype.card L ≤ Z.card) (hJ : J.Nonempty)
    (hf : ∀ j ∈ J, Z ⊆ (F j).erase d) :
    ∃ R : L → Finset Y, Representatives F J d R ∧ (pool R).card ≤ Fintype.card L := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card L ≤ Fintype.card ↥Z by rwa [Fintype.card_coe])
  let R (a : L) : Finset Y := {(f a).val}
  refine ⟨R,⟨fun _ => (card_singleton _).le.trans (card_pos.mpr hJ),?_,?_⟩,?_⟩
  · intro a b h
    exact disjoint_singleton.mpr (fun he => h (f.injective (Subtype.ext he)))
  · intro j hj a
    exact ⟨_,mem_singleton_self _,(mem_erase.mp (hf j hj (f a).property)).symm⟩
  · exact card_biUnion_le.trans (by simp [R])

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
