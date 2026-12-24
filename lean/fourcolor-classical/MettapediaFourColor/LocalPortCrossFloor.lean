import MettapediaFourColor.LocalPortCrossHeat

/-!
# The cost of the available rim edges

Each six covers its own position in the tiling. Each incident
six-six edge adds another cover there. Count these extra covers
at both ends. A marked edge costs two fees, so an odd spare fee
cannot buy a whole new tile.
-/
namespace FourColor.Augment.Local.Port.Wheel.Budget
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open CurvatureSixStarSupply EvenWheelBoundaryReading
set_option synthInstance.maxSize 4096
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
    {x y z u v : V}


variable {n : ℕ} (geo : WheelGeometricDomain.Data R)
  (d : G.Dart) (deg : G.degree d.fst = n + 5)
local notation "P" => petal R d (n := n)
local notation "p" => Tile.degrees (n := n) R d
local notation "w" => fun i : Index n => fee G d.fst (P i)
open Tile

theorem edge_cost {r t f : Index n → ℕ} (b : Tiling r t f) :
    n + 5 + 2 * (∑ i, links r i) ≤ 3 * ((2 * (∑ i, c r i) + ∑ i, f i) / 2) := by
  have point (i : Index n) : 1 + links r (i-1) + links r i ≤ mult r t i := by
    by_cases six : r i = 6
    · simp only [links,sixPlace,sub_add_cancel,six,↓reduceIte,mul_one,one_mul,mult,c]
      split_ifs <;> omega
    simp only [links,sixPlace,sub_add_cancel,six,↓reduceIte,mul_zero,zero_mul,add_zero]
    exact b.all i
  have hits := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  have fees := Finset.sum_le_sum (s := Finset.univ) fun i _ => b.pays i
  simp only [Finset.sum_add_distrib,Tile.shift,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_one,length_sum,show Fintype.card (Index n) = n+5 from Fintype.card_fin _]
    at hits fees
  omega

include geo deg in
theorem rounded (hi : 7 ≤ G.degree d.fst) (need : Middle G d.fst) :
    G.degree d.fst + 2 * allowance G d.fst ≤ 3 * (score G d.fst / 2) := by
  obtain ⟨b,e⟩ := Tile.read geo d deg hi need
  have h := edge_cost b
  rw [e] at h
  have := edge_limit geo d deg
  omega

def net (G : SimpleGraph V) [G.LocallyFinite] (price : ℕ) (y : V) :=
  price * score G y + claim G y - paid G y

theorem floor_twelve {d s a c h : ℕ} (claim_bound : 2 * (d + h) ≤ 2 * s + c)
    (slots_bound : d + 2 * a ≤ 3 * (s / 2)) (long : 13 ≤ d) :
    24 + a ≤ 2 * s + c := by
  by_cases low : s ≤ 12
  · omega
  by_cases odd : s = 13
  · omega
  omega

theorem net_total (price : ℕ) (pos : 1 ≤ price)
    (total : (∑ y ∈ high G, score G y) + 24 ≤ 12 * highCount G)
    (limit : ∀ y ∈ high G, paid G y ≤ score G y)
    (bound : (∑ y ∈ high G, claim G y) ≤ ∑ y ∈ high G, paid G y) :
    (∑ y ∈ high G, net G price y) + 24 * price ≤ 12 * price * highCount G := by
  have pay : (∑ y ∈ high G, (net G price y + paid G y)) =
      ∑ y ∈ high G, (price * score G y + claim G y) := by
    refine Finset.sum_congr rfl fun y hy => Nat.sub_add_cancel ?_
    have le : score G y ≤ price * score G y :=
      Nat.le_mul_of_pos_left _ pos
    exact (limit _ hy).trans (le.trans (Nat.le_add_right _ _))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at pay
  have t := Nat.mul_le_mul_left price total
  rw [mul_add,mul_comm price 24,← mul_assoc,mul_comm price 12] at t
  omega

end
end FourColor.Augment.Local.Port.Wheel.Budget
