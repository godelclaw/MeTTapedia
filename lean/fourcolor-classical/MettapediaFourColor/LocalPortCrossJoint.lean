import MettapediaFourColor.LocalPortCrossSide
import MettapediaFourColor.LocalPortCrossFloor

/-!
# Counting the same two places in both directions

At each six reserve its two places for adjacent unpaid fives.
A single five needs one place at each of its two sixes. A paired
five needs two at the same six. The other end of a crossing can
pay from places unused by this count.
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

include geo deg in
theorem shared_capacity (hi : 7 ≤ G.degree d.fst) (need : Middle G d.fst)
    (law : SingleSide G) :
    2 * (G.degree d.fst + contacts G d.fst) + allowance G d.fst ≤
      2 * score G d.fst + claim G d.fst := by
  obtain ⟨b,e⟩ := Tile.read geo d deg hi need
  have count : (∑ i, due G d.fst (P i)) = claim G d.fst := by
    apply rim_sum geo d deg
    exact fun _ h => ite_eq_right (fun c => h c.edge)
  have pay : (∑ i, grant G d.fst (P i)) = allowance G d.fst := by
    apply rim_sum geo d deg
    intro x h
    exact ite_eq_right (by rintro ⟨_,_,_,a⟩; exact h a.second.symm)
  have right : (∑ i, double p (w) (i+1)) = ∑ i, double p (w) i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) (double p (w))
  have use := Finset.sum_le_sum (s := Finset.univ) fun i _ => demand b i
  have cap := Finset.sum_le_sum (s := Finset.univ) fun i _ => side_capacity geo d deg b law hi i
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    show Fintype.card (Index n) = n+5 from Fintype.card_fin _] at use
  rw [Tile.edges (unpaid p (w)) (sixPlace p)] at use
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,count,pay,Tile.shift,right,
    high_count geo d deg] at cap
  change 2 * (∑ i, c p i) + (∑ i, (w) i) = score G d.fst at e
  have combine (len h c f D S q r score : ℕ)
      (first : len + D ≤ c + f + S)
      (second : 2 * S + 2 * h + r ≤ 2 * c + q + D + D)
      (eq : 2 * c + f = score) : 2 * (len + h) + r ≤ 2 * score + q := by omega
  rw [deg]
  exact combine _ _ _ _ _ _ _ _ _ use cap e

end
end FourColor.Augment.Local.Port.Wheel.Budget
