import MettapediaFourColor.LocalPortEntryRim

/-!
# One allowance per distinct pentagon

At a pentagon with k high neighbours we can spend six units per
contact beyond the first. A pentagon without the short contact
condition has k at least three, with no flanked incidence. Its
four units per contact fit. A pentagon with an eligible entrance
needs at most five further units in total, even if several hubs
could use it.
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

variable {V : Type} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]

theorem exceptional_rate {x : V} (five : G.degree x = 5) {y : V} :
    rate G y x ≤ 5 + if 3 ≤ contacts G x ∧ flanked G y x then 1 else 0 := by
  simp only [rate,fee,five,↓reduceIte]
  split_ifs <;> omega

variable {G} {R : Data G} (geo : WheelGeometricDomain.Data R)

include geo

theorem no_short {x y : V} (five : G.degree x = 5) (no : ¬ shortSide G x)
    (link : G.Adj y x) : rate G y x ≤ 4 := by
  have none : ¬ flanked G y x := by
    intro b
    let d : G.Dart := ⟨(x,y),link.symm⟩
    have deg : G.degree d.fst = 0 + 5 := five
    have a := Fan.read geo d deg
    have zero : petal R d (0 : Index 0) = y := by
      change (WheelNeighborhood.around R d 0).snd = y
      rw [WheelNeighborhood.around,pow_zero]
      rfl
    have t := a.next 0
    rw [zero] at t
    exact no (.inl ⟨_,a.spoke _,b _ (a.spoke _) t⟩)
  simp only [rate,fee,five,none,no,and_false,↓reduceIte]
  split_ifs <;> omega

theorem rates {x : V} (five : G.degree x = 5) :
    (∑ y ∈ high G, if G.Adj y x then rate G y x else 0) ≤
      6 * (contacts G x - 1) + if x ∈ entries G then 5 else 0 := by
  rw [← Finset.sum_filter]
  let S := (high G).filter (fun y => G.Adj y x)
  have size : S.card = contacts G x := rfl
  change (∑ y ∈ S, rate G y x) ≤ _
  by_cases no : shortSide G x
  · by_cases entry : x ∈ entries G
    · rw [ite_eq_left entry]
      have upper := Finset.sum_le_sum (s := S) (fun y _ => exceptional_rate G (y := y) five)
      rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.card_filter] at upper
      by_cases many : 3 ≤ contacts G x
      · simp only [many,true_and] at upper
        have one : (S.filter (fun y => flanked G y x)).card ≤ 1 :=
          only_extra geo x five many
        omega
      simp only [many,false_and,Finset.filter_false,Finset.card_empty] at upper
      omega
    have bound := fee_bound geo x five
    rw [← Finset.sum_filter] at bound
    have exact_rate (y : V) (hy : y ∈ S) : rate G y x = 3 * fee G y x := by
      have far : ¬score G y ≤ 11 := fun h =>
        entry (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,five⟩,
          no,y,(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2,h⟩)
      simp [rate,five,far]
    rw [Finset.sum_congr rfl exact_rate,← Finset.mul_sum]
    change (∑ y ∈ S, fee G y x) ≤ _ at bound
    omega
  have many : 3 ≤ contacts G x := Nat.lt_of_not_ge (fun h => no (.inr h))
  have upper : (∑ y ∈ S, rate G y x) ≤ ∑ _y ∈ S, 4 :=
    Finset.sum_le_sum (fun y hy => no_short geo five no (Finset.mem_filter.mp hy).2)
  rw [Finset.sum_const,smul_eq_mul,size] at upper
  omega

end Budget
end
end FourColor.Augment.Local.Port.Wheel
