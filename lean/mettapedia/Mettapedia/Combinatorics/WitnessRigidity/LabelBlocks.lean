import Mettapedia.Combinatorics.WitnessRigidity.LabelBank
import Mettapedia.Combinatorics.WitnessRigidity.LabelSharp

/-!
# A lower bound for any family chosen before the filters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K B Y L : Type*}

/-- B indexes the available pairs of deletion points and labelings.
The family must have a successful member against every K-indexed list. -/
def Universal (K : Type*) (d : B → Y) (g : B → Y → L) :=
  ∀ F : K → Finset Y, ∃ i, Complete (g i) F (d i)

variable [Fintype L]

/-- Every deletion in a set of size at most the alphabet is blocked,
independently of the choice of function. -/
theorem blocks {f : Y → L} {d : Y} {F : K → Finset Y} {k : K}
    (h : d ∈ F k) (hs : (F k).card ≤ Fintype.card L) :
    ¬ Complete f F d := fun hc => (not_lt_of_ge hs) (obstruction hc h)

theorem group_blocks [Fintype B] (d : B → Y) (e : B ↪ K × L) :
    ∃ F : K → Finset Y, ∀ i (f : Y → L), ¬ Complete f F (d i) := by
  let T (k : K) := univ.filter (fun i => (e i).1 = k)
  refine ⟨fun k => (T k).image d,?_⟩
  intro i f
  apply blocks (k := (e i).1)
  · exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · apply card_image_le.trans
    have hu : Set.InjOn (fun j => (e j).2) ↑(T (e i).1) := by
      intro a ha b hb he
      exact e.injective (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he)
    exact (card_image_iff.mpr hu).symm.le.trans (card_le_univ _)

theorem universal_lower [Fintype B] [Fintype K] {d : B → Y} {g : B → Y → L}
    (h : Universal K d g) :
    Fintype.card K * Fintype.card L < Fintype.card B := by
  by_contra! hsmall
  rw [← Fintype.card_prod] at hsmall
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsmall
  obtain ⟨F,hF⟩ := group_blocks d e
  obtain ⟨i,hi⟩ := h F
  exact hF i (g i) hi

/-- A single revealed deletion is defeated by its singleton filter. -/
theorem known_deletion [Nonempty K] [Nonempty L] (d : Y) (g : B → Y → L) :
    ¬ Universal K (fun _ => d) g := by
  intro h
  obtain ⟨i,hi⟩ := h (fun _ => {d})
  obtain ⟨k⟩ := ‹Nonempty K›
  exact blocks (F := fun _ : K => {d}) (f := g i) (k := k) (mem_singleton_self d)
    (by rw [card_singleton]; exact Fintype.card_pos) hi

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
