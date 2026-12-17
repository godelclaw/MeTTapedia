import Mettapedia.Combinatorics.WitnessRigidity.InteriorGrowth

/-!
# Exclusion of a four-bit pivot with a partially visible space

Hidden dimensions require space in the empty cell. The products of
visible residuals with bits consume space on the complementary cells.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem price_at (p : Pivot f Y) (h : Visible f Y) (big : 4 ≤ Y.card)
    (hi : i ∈ Y) (pos : 0 < countAt (residualSpace f Y) i) :
    countAt (residualSpace f Y) i + 1 +
      (if countAt (residualSpace f Y) i < visibleRank f Y then 2 else 0) ≤
    finrank F (products Y (residualSpace f Y)) := by
  let V := residualSpace f Y
  let W := products Y V
  have d : countAt V i < countAt W i := growth p h big le_rfl hi pos
  have e : countAt W i + finrank F (lost W i true) = finrank F W :=
    rank_nullity W (cut F i true)
  change countAt V i + 1 + (if countAt V i < visibleRank f Y then 2 else 0) ≤ finrank F W
  split
  · rename_i v
    have := lost_products p h big (V := V) (i := i) le_rfl v
    change 2 ≤ finrank F (lost W i true) at this
    omega
  omega

theorem visible_cost (p : Pivot f Y) (h : Visible f Y) (four : Y.card = 4)
    (cap : ∀ i ∈ Y, countAt (residualSpace f Y) i ≤ 2)
    (live : 0 < visibleRank f Y) :
    let t := finrank F (products Y (residualSpace f Y))
    2 ≤ t ∧ (2 ≤ visibleRank f Y → 3 ≤ t) ∧ (3 ≤ visibleRank f Y → 5 ≤ t) := by
  intro t
  obtain ⟨i,hi,pos⟩ := positive_bit live
  have l := price_at p h four.ge hi pos
  change _ ≤ t at l
  have := cap i hi
  refine ⟨by omega,by split at l <;> omega,fun big => ?_⟩
  obtain ⟨D,a⟩ := sample_high p h four.ge
  obtain ⟨j,hj,b⟩ : ∃ j ∈ Y, 2 ≤ countAt (residualSpace f Y) j := by
    by_contra! no
    have u := incidence_le a (n := 1) (fun j hj => Nat.le_of_lt_succ (no j hj))
    rw [four,a.size] at u
    unfold visibleRank at big
    omega
  have w := price_at p h four.ge hj (by omega)
  change _ ≤ t at w
  have := cap j hj
  split at w <;> omega

theorem no_partial (p : Pivot f Y) (h : Visible f Y) (r : rank f Y = 4)
    (big : 4 ≤ Y.card) (low : weight f < 2*2^Y.card)
    (cap : ∀ i ∈ Y, countAt (residualSpace f Y) i ≤ 2) :
    visibleRank f Y = 0 := by
  by_contra! nz
  have miss := unseen p h big low cap
  have four := four_bits p big r miss
  obtain ⟨a,b,c⟩ := visible_cost p h four cap (Nat.pos_of_ne_zero nz)
  have pay := product_cost p big
  have room := hidden_min p big (by omega)
  have e := hidden_bound p
  have d : finrank F (hidden Y (residualSpace f Y)) = 4 - visibleRank f Y := by
    have := partition_rank f Y
    omega
  unfold Estimate at e
  rw [d] at e
  rw [four] at low pay room e
  norm_num at low pay room e
  have t : visibleRank f Y = 1 ∨ visibleRank f Y = 2 ∨ visibleRank f Y = 3 := by omega
  rcases t with v|v|v <;> rw [v] at e <;> norm_num at e <;> omega

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
