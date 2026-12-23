import MettapediaFourColor.LocalPortTileCharge

/-!
# A high vertex that can pay for shared seams

An incidence costs at most two units. Counting from the pentagons
first charges at most twice the number of excess high contacts.
Counting the same incidences from the hubs then allows one hub to
be selected with total bill strictly below twelve.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Budget
open CurvatureSixStarSupply
local instance (W : Type) : DecidableEq W := Classical.typeDecidableEq W

variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R)

theorem sum_fee (y : V) :
    (∑ x ∈ G.neighborFinset y, fee G y x) =
    ∑ x ∈ fives G, if G.Adj y x then fee G y x else 0 := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro x hx
    exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hx).2
  intro x hx hn
  have ne : G.degree x ≠ 5 := fun d => hn (Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩,(G.mem_neighborFinset _ _).mp hx⟩)
  simp [fee,ne]

include geo

theorem fee_bound (x : V) (five : G.degree x = 5) :
    (∑ y ∈ high G, if G.Adj y x then fee G y x else 0) ≤ 2 * (contacts G x - 1) := by
  rw [← Finset.sum_filter]
  let S := (high G).filter (fun y => G.Adj y x)
  change (∑ y ∈ S, fee G y x) ≤ 2 * (contacts G x - 1)
  have size : S.card = contacts G x := rfl
  by_cases three : 3 ≤ contacts G x
  · have two : 2 ≤ contacts G x := by omega
    simp only [fee,five,two,three,↓reduceIte,true_and,Finset.sum_add_distrib,
      Finset.sum_const,smul_eq_mul,mul_one,← Finset.card_filter]
    have one : (S.filter (fun y => flanked G y x)).card ≤ 1 := only_extra geo x five three
    omega
  by_cases two : 2 ≤ contacts G x <;> simp [fee,five,three,two,size]
  omega

theorem budget :
    (∑ y ∈ high G, (score G y - 2 * other G y)) ≤
      2 * ∑ x ∈ fives G, (contacts G x - 1) := by
  simp only [score,Nat.add_sub_cancel_left,sum_fee]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum (fun x hx => fee_bound geo x (Finset.mem_filter.mp hx).2)

theorem select_fee (euler : (fives G).card = 12 + negativeCurvature G)
    (need : ∀ x ∈ fives G, 1 ≤ contacts G x)
    (reserve : ∀ y ∈ high G, 2 ≤ other G y) :
    ∃ y ∈ high G, score G y ≤ 11 := by
  have book := account G euler need reserve
  have enough := budget geo
  by_contra! h
  have bound : (∑ _y ∈ high G, 8) ≤
      ∑ y ∈ high G, (score G y - 2 * other G y + 2 * (other G y - 2)) := by
    refine Finset.sum_le_sum ?_
    intro y hy
    specialize h y hy
    specialize reserve y hy
    omega
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at bound
  unfold highCount at book
  omega

end Budget
end
end FourColor.Augment.Local.Port.Wheel
