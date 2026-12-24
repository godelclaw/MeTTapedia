import MettapediaFourColor.LocalPortRegionTurnBack

/-!
# Parity of a complementary separator

On either side the other matching pairs all vertices except one.
The degree sum then transfers that parity to the boundary.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Wall
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
variable {S : V → Prop} {d : K.Dart} {m : V} {R : V → V → V}

open GoertzelV24MinimalTriangleFree

omit [DecidableEq V] [DecidableRel K.Adj] in
theorem Isolated.odd (h : Isolated K H i j S) (t : Partner K F H i j) :
    Odd (side S).card := by
  have a := t.symm.weight_iff S (fun _ _ b e => h.closed b e)
  simp only [h.inside,h.outside,ite_true,ite_false,add_zero,Local.weight,
    Finset.sum_const,nsmul_eq_mul,mul_one] at a
  change ((side S).card : F2) = 1 at a
  rw [← Nat.not_even_iff_odd]
  rintro ⟨k,e⟩
  rw [e,← two_mul,Nat.cast_mul,Nat.cast_ofNat,show (2 : F2) = 0 by decide +kernel,
    zero_mul] at a
  exact zero_ne_one a

include g in
theorem Isolated.odd_width (h : Isolated K H i j S) (t : Partner K F H i j) :
    Odd (width K S) := by
  have a := card_crossingEdgeFinset_add_twice_internal_eq_three_mul (G := K)
    (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (g.cubic v)) S
  rw [card_crossingEdgeFinset_eq_card_crossingSideDart,Nat.card_eq_fintype_card
    (α := {v // S v}),← size_side] at a
  obtain ⟨k,c⟩ := h.odd t
  unfold width
  rw [Nat.odd_iff]
  omega

include g in
theorem Isolated.alternative (h : Isolated K H i j S) (t : Partner K F H i j)
    (internal : CubicDualInternallySixConnected K) (small : width K S < 7) :
    (side S).card ≤ 5 ∨ (side fun v => ¬ S v).card ≤ 5 := by
  by_contra! e
  have lo := six g internal (S := S) e.1 e.2
  obtain ⟨k,c⟩ := h.odd_width g t
  omega

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
