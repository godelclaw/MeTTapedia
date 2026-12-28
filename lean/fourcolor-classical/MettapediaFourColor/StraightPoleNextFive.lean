import MettapediaFourColor.StraightPoleExposeOther
import MettapediaFourColor.StraightPoleOpenMove
import MettapediaFourColor.StraightPoleStaggerLink

/-!
# Read the pentagon at distance two from a large neighbour
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Fin.NatCast
open GeometricWheelIndependentHats (seam petal_seam_iff)

/-- Position p lies between a and a further pentagon t in the link of b. -/
def NextFive (G : SimpleGraph W) [G.LocallyFinite] (a b : W) :=
  ∃ p t, G.Adj a p ∧ G.Adj b p ∧ G.Adj b t ∧ G.Adj p t ∧ a ≠ t ∧ G.degree t = 5

include geo in
theorem stagger_next (star : Staggered R b) (ab : G.Adj a b) (high : 7 ≤ G.degree a) :
    NextFive G a b := by
  let d : G.Dart := ⟨(b,a),ab.symm⟩
  have num : G.degree d.fst = 2+5 := star.1
  have l := places_adj geo d num 0
  have r := places_adj geo d num 1
  have h : places R d (0 : Index 2) = a := by
    change ((R.vertexRotation ^ (0 : ℕ)) d).snd = a
    rw [pow_zero]
    rfl
  have ne := places_ne geo d num 0
  rw [h] at l ne
  exact ⟨places R d (1 : Index 2),places R d (2 : Index 2),l,petal_adjacent R d _,
    petal_adjacent R d _,r,ne,stagger_outside geo star high ab.symm
      (petal_adjacent R d (-(1 : Index 2))) (petal_adjacent R d _) l r ne⟩

include geo in
theorem read_next (d : G.Dart) (num : G.degree d.fst = 2+5) (i : Index 2)
    (side : NextFive G d.fst (places R d i)) :
    ∃ j, (j = i ∨ j = i+1) ∧ G.degree (seam R geo d num (-j)) = 5 := by
  obtain ⟨p,t,ap,bp,bt,pt,ne,dt⟩ := side
  obtain ⟨u,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic num ap
  have loc : u = -i + 1 ∨ -i = u + 1 :=
    (petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial _ _).mp bp
  have move (j : Index 2) (left : G.Adj (places R d (j-1)) t) (right : G.Adj (places R d j) t) :
      G.degree (seam R geo d num (-j)) = 5 := by
    have outside : seam R geo d num (-j) ≠ d.fst :=
      WheelHatReading.hat_ne_hub R d geo.cyclic num geo.triangular
        (fun k => geo.minimum_degree (petal R d k)) _
    have edge : G.Adj (places R d (j-1)) (places R d j) := by
      simpa only [sub_add_cancel] using places_adj geo d num (j-1)
    have other : seam R geo d num (-j) = t :=
      second_side geo edge (petal_adjacent R d _).symm (petal_adjacent R d _).symm
        ((petal_seam_iff R geo d num _ _).mpr (.inr (by abel)))
        ((petal_seam_iff R geo d num _ _).mpr (.inl rfl)) left right outside.symm ne
    exact other ▸ dt
  rcases loc with l|r
  · exact ⟨i,.inl rfl,move i (by rw [places,show -(i-1) = u by rw [l]; abel]; exact pt) bt⟩
  refine ⟨i+1,.inr rfl,move _ (by rw [add_sub_cancel_right]; exact bt) ?_⟩
  rw [places,show -(i+1) = u by rw [neg_add,r]; abel]
  exact pt

end
end FourColor.Augment.Local.Straight.Surround
