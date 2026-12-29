import Mettapedia.Combinatorics.WitnessRigidity.LabelSharp
import Mettapedia.Combinatorics.WitnessRigidity.LabelTransversal

/-!
# The exact threshold for choosing a labeling after seeing all columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Nonempty L] {R : L → Finset Y}

theorem Representatives.extend (h : Representatives F J d R) :
    ∃ f : Y → L, ∀ j ∈ J, ∀ a, ∃ y ∈ F j, y ≠ d ∧ f y = a := by
  let f := fun y => if hy : ∃ a, y ∈ R a then hy.choose else Classical.arbitrary L
  refine ⟨f,fun j hj a => ?_⟩
  obtain ⟨y,hy,hu,hne⟩ := h.meets j hj a
  refine ⟨y,hu,hne,?_⟩
  have he : ∃ a, y ∈ R a := ⟨a,hy⟩
  unfold f
  rw [dite_eq_left he]
  exact Classical.byContradiction fun hn =>
    disjoint_left.mp (h.separate hn) he.choose_spec hy

variable [Fintype L] [Fintype K] [Fintype Y]

theorem post_choice (F : K → Finset Y)
    (hu : Fintype.card K * Fintype.card L < Fintype.card Y) :
    ∃ (f : Y → L) (d : Y), Complete f F d := by
  obtain ⟨d,h⟩ := low_point F univ (q := Fintype.card L) (by rwa [card_univ])
  obtain ⟨R,hR⟩ := h.representatives (d := d) (fun _ hj => (mem_filter.mp hj).2)
  obtain ⟨f,hf⟩ := hR.extend
  exact ⟨f,d,fun k hk => hf k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩

omit [Nonempty L] in
theorem small_partition (hu : Fintype.card Y ≤ Fintype.card K * Fintype.card L) :
    ∃ F : K → Finset Y, ∀ (f : Y → L) d, ¬ Complete f F d := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Y ≤ Fintype.card (K × L) by rwa [Fintype.card_prod])
  let B (k : K) := univ.filter (fun y => (e y).1 = k)
  refine ⟨B,fun f d h => ?_⟩
  let k := (e d).1
  have ht := obstruction h (k := k) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have he (y : ↥(B k)) : (e y).1 = k := (mem_filter.mp y.property).2
  have hi : Function.Injective (fun y : ↥(B k) => (e y).2) := fun x y hxy =>
    Subtype.ext (e.injective (Prod.ext ((he x).trans (he y).symm) hxy))
  have hl := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe] at hl
  exact (not_lt_of_ge hl) ht

theorem post_iff :
    (∀ F : K → Finset Y, ∃ (f : Y → L) (d : Y), Complete f F d) ↔
      Fintype.card K * Fintype.card L < Fintype.card Y := by
  refine ⟨fun h => ?_,fun h F => post_choice F h⟩
  by_contra! hle
  obtain ⟨F,hF⟩ := small_partition hle
  obtain ⟨f,d,hf⟩ := h F
  exact hF f d hf

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
