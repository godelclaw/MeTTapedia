import Mettapedia.Combinatorics.WitnessRigidity.PlaneLayers

/-!
# Six outputs on a plane where the first reading is affine

Order the three rows by the first reading. Either each row contains
two outputs, or at least two rows contain three.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Plane
open Finset Module Peirce Mettapedia.Combinatorics.WitnessRigidity.Flag
open scoped Classical

variable {Y : Type*} [AddCommGroup Y] [Module F Y]

theorem square {A : Finset Y} {a v z : Y}
    (i : ∀ t : F, a + t • v + t^2 • z ∈ A) (n : z ≠ 0) : 2 ≤ #A := by
  obtain ⟨l,h⟩ := dual n
  have t := scalar (l a) (l v) (l z) (by rw [h];exact one_ne_zero)
  apply t.trans
  refine le_trans (card_le_card ?_) (card_image_le (s := A) (f := l))
  intro y j
  obtain ⟨s,_,rfl⟩ := mem_image.mp j
  exact mem_image.mpr ⟨_,i s,by rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]⟩

theorem affine_line {A : Finset Y} {a v : Y}
    (i : ∀ t : F, a + t • v ∈ A) (n : v ≠ 0) : 3 ≤ #A := by
  rw [← ZMod.card 3,← card_univ]
  exact card_le_card_of_injOn (fun t : F => a + t • v) (fun _ _ => i _)
    (fun _ _ _ _ h => smul_left_injective F n (add_left_cancel h))

theorem rows {A : Finset Y} (p : Y → F) {a v : F → Y} {z : Y}
    (i : ∀ r t : F, a r + t • v r + t^2 • z ∈ A ∧ p (a r + t • v r + t^2 • z) = r)
    (n : z ≠ 0 ∨ Function.Injective v) : 6 ≤ #A := by
  let R (r : F) := A.filter (fun y => p y = r)
  have f : ∑ r, #(R r) = #A := by
    simpa [R] using sum_card_fiberwise_eq_card_filter A univ p
  have g (r t : F) : a r + t • v r + t^2 • z ∈ R r := mem_filter.mpr (i r t)
  rw [← f]
  by_cases c : z = 0
  · have inj := n.resolve_left (not_not.mpr c)
    let T := univ.filter (fun r => ¬v r = 0)
    have b : 2 ≤ #T := by
      have u : #(univ.filter fun r => v r = 0) ≤ 1 := by
        apply card_le_one.mpr
        exact fun _ j _ k => inj ((mem_filter.mp j).2.trans (mem_filter.mp k).2.symm)
      have t := card_filter_add_card_filter_not (s := univ) (fun r => v r = 0)
      rw [card_univ,ZMod.card] at t
      unfold T
      omega
    have d : #T * 3 ≤ ∑ r ∈ T, #(R r) := by
      rw [← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro r j
      exact affine_line (a := a r) (fun t => by simpa [c] using g r t) (mem_filter.mp j).2
    exact (show 6 ≤ #T * 3 by omega).trans
      (d.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)))
  have t : ∑ _ : F, 2 = 6 := by simp [ZMod.card,F]
  rw [← t]
  exact sum_le_sum (fun r _ => square (g r) c)

end Mettapedia.Combinatorics.WitnessRigidity.Plane
