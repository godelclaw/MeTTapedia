import Mettapedia.Combinatorics.WitnessRigidity.MomentContraction

/-!
# Local tests and the vanishing order inside a fibre

Vanishing on all small extensions of Y is exactly vanishing to the
corresponding order in each of its cells. A global bound on the number
of nonzero entries can replace the tests by truncated zero faces.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g h u v : Finset ι → K} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}

def piece (f : Finset ι → K) (Y y x : Finset ι) := if x ∩ Y = y then f x else 0

theorem piece_empty (f : Finset ι → K) (Y y : Finset ι) :
    face (piece f Y y) ∅ ∅ = face f Y y := by
  simp [face,piece,sum_filter]

theorem piece_test (f : Finset ι → K) (hy : y ⊆ Y) (T : Finset ι) :
    face (piece f Y y) T ∅ = if Disjoint y T then face f (Y ∪ T) y else 0 := by
  by_cases d : Disjoint y T
  · rw [ite_eq_left d,face,face,sum_filter,sum_filter]
    apply sum_congr rfl
    intro x _
    have eq : x ∩ (Y ∪ T) = y ↔ x ∩ T = ∅ ∧ x ∩ Y = y := by
      constructor
      · intro g
        constructor
        · rw [← disjoint_iff_inter_eq_empty]
          exact disjoint_left.mpr fun i hi ht =>
            disjoint_left.mp d (g ▸ mem_inter.mpr ⟨hi,mem_union_right _ ht⟩) ht
        have hg := congrArg (· ∩ Y) g
        simpa only [inter_assoc,inter_eq_left.mpr hy,
          inter_eq_right.mpr (subset_union_left (s₁ := Y) (s₂ := T))] using hg
      rintro ⟨h,e⟩
      rw [inter_union_distrib_left,h,e,union_empty]
    unfold piece
    simp only [eq,ite_and]
  rw [ite_eq_right d]
  apply sum_eq_zero
  intro x hx
  have dis : Disjoint x T := disjoint_iff_inter_eq_empty.mpr (mem_filter.mp hx).2
  have n : x ∩ Y ≠ y := fun g => d (g ▸ dis.mono_left (inter_subset_left (s₂ := Y)))
  exact ite_eq_right n

theorem vanish_piece (hy : y ⊆ Y) (zeros : ∀ S : Finset ι, (S \ Y).card ≤ k → face f S = 0) :
    Vanishes (piece f Y y) (k+1) := by
  intro T ht
  have sub : (Y ∪ T) \ Y ⊆ T := by intro i hi; simp at hi; tauto
  rw [piece_test f hy,zeros _ ((card_le_card sub).trans (by omega))]
  simp

variable [DecidableEq K]

theorem piece_weight (f : Finset ι → K) (Y y : Finset ι) :
    weight (piece f Y y) = (cell f Y y).card := by
  unfold weight
  congr 1
  ext x
  by_cases e : x ∩ Y = y <;> simp [mem_cell,piece,e]

theorem Window.cell_order (e : Window Y k n f 0) (low : weight f < 2^n)
    (hy : y ⊆ Y) : Vanishes (piece f Y y) (k+1) := by
  apply vanish_piece hy
  intro S hs
  rw [e.project hs (by rwa [sub_zero])]
  funext z
  simp [face]

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
