import Mettapedia.Combinatorics.WitnessRigidity.InteriorVisible

/-!
# The empty label accounts for all remaining dimensions
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem partition_rank (f : Finset ι → F) (Y) :
    visibleRank f Y + finrank F (hidden Y (residualSpace f Y)) = rank f Y :=
  rank_nullity _ _

theorem confined (a : u ∈ hidden Y (residualSpace f Y)) (x) (nz : u x ≠ 0) :
    x ∩ Y = ∅ := by
  by_contra v
  have t := (keep_ne (P := fun x => x ∩ Y ≠ ∅) (u := u)).mpr ⟨v,nz⟩
  exact t (congrFun (LinearMap.mem_ker.mp a.2) x)

theorem carries_hidden (f : Finset ι → F) (Y) :
    Carries (cell f Y ∅) (hidden Y (residualSpace f Y)) := by
  intro u hu x hx
  have r := confined hu x hx
  obtain ⟨g,_,rfl⟩ := full f _ _ hu.1
  exact mem_cell.mpr ⟨left_ne_zero_of_mul hx,r⟩

theorem hidden_min (p : Pivot f Y) (big : 4 ≤ Y.card)
    (miss : visibleRank f Y < rank f Y) :
    2^(Y.card-1) < (cell f Y ∅).card := by
  have t := partition_rank f Y
  obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.finrank_eq_zero.mpr
    (show finrank F (hidden Y (residualSpace f Y)) ≠ 0 by omega))
  obtain ⟨g,lg,rfl⟩ := full f _ _ hu.1
  have w := (full f Y).order p hu.1
  have r : sliceAt Y ∅ (f*g) = f*g := by
    funext x
    by_cases v : (f*g) x = 0
    · simp [sliceAt,keep,v]
    exact keep_eq (confined hu x v)
  have z : pairing f Y g g ∅ = 0 := by
    have d := w.mul_linear lg.linear ∅ (by rw [card_empty]; omega)
    change face (f*g*g) Y ∅ = 0
    have l : face ((sliceAt Y ∅ (f*g))*g) ∅ ∅ = 0 := by rw [r]; exact d
    simpa [face,sliceAt,keep,ite_mul,sum_filter] using l
  have mn := Direction.minimum (Direction.mk lg (live_iff.mpr ne) w)
  rw [← r,slice_weight] at mn
  exact lt_of_le_of_lt mn (spare p (empty_subset _) z)

theorem hidden_bound (p : Pivot f Y) :
    Estimate (finrank F (hidden Y (residualSpace f Y))) (Y.card-1) (cell f Y ∅).card :=
  (carries_hidden f Y).generalized (inf_le_left.trans ((full f Y).order p))

theorem four_bits (p : Pivot f Y) (big : 4 ≤ Y.card) (r : rank f Y = 4)
    (miss : visibleRank f Y < 4) : Y.card = 4 := by
  have c := hidden_min p big (by omega)
  obtain ⟨T,sub,sz,q⟩ := minimum_coordinates p
  have cap := q.cell_bound sub ∅
  rw [sz,Nat.add_sub_cancel_left] at cap
  unfold rank at r
  rw [r] at cap
  have := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (c.trans_le cap)
  omega

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
