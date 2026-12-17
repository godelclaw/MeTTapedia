import Mettapedia.Combinatorics.WitnessRigidity.InteriorPlaces

/-!
# Four fully visible dimensions cost twice the minimum
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem Saturated.twice {D : Finset (Finset ι)} (a : Saturated (residualSpace f Y) Y D)
    (p : Pivot f Y) (h : Visible f Y) : 2*2^Y.card ≤ weight f := by
  have t := sum_le_sum (s := Y.powerset) fun _ hy => a.places p h (mem_powerset.mp hy)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_powerset,sum_cell_card] at t
  have e : ∑ y ∈ Y.powerset, (D.filter (fun x => y ⊆ x ∩ Y)).card = D.card * 4 := by
    simp only [card_filter]
    rw [sum_comm]
    have w (x) (hx : x ∈ D) : ∑ y ∈ Y.powerset, (if y ⊆ x ∩ Y then 1 else 0 : ℕ) = 4 := by
      have q : Y.powerset.filter (fun y => y ⊆ x ∩ Y) = (x ∩ Y).powerset := by
        ext y
        simp only [mem_filter,mem_powerset]
        exact and_iff_right_of_imp fun h => h.trans inter_subset_right
      rw [← card_filter,q,card_powerset,a.pair x hx]
      decide
    rw [sum_congr rfl w,sum_const,smul_eq_mul]
  rw [e,a.count,a.four] at t
  rw [a.four]
  omega

theorem unseen (p : Pivot f Y) (h : Visible f Y) (big : 4 ≤ Y.card)
    (light : weight f < 2*2^Y.card)
    (cap : ∀ i ∈ Y, countAt (residualSpace f Y) i ≤ 2) :
    visibleRank f Y < 4 := by
  obtain ⟨D,a⟩ := sample_high p h big
  by_contra! no
  have b : 4 ≤ D.card := by rw [a.size]; exact no
  have u := incidence_le a cap
  have e : D.card ≤ 4 := by
    by_contra! v
    have := Nat.mul_le_mul_right (Y.card - 2) (show 5 ≤ D.card by omega)
    omega
  exact light.not_ge ((saturation a big (le_antisymm e b) cap).twice p h)

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
