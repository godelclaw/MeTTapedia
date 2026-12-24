import MettapediaFourColor.LocalPortRegionTwo

/-!
# Inward crossings by the second circuit

A circuit through the mark separates the sector containing the mark
from the opposite sector. A second circuit can change the observation
along the opposite sectors only by taking an inward matching spoke.
The test records membership in the circuit at the same endpoint.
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
variable {S : V → Prop} {d w : V → V → Ink} {m : V} {R : V → V → V}

def Pierces (K F H : SimpleGraph V) (x y : V) (d : V → V → Ink) (i j : V) :=
  (K \ F).Reachable x i ∧ F.Adj i j ∧ (d i j).2 ≠ (d x y).2 ∧
  (K \ H).Reachable x i ∧ (K \ H).Adj i j

def Quiet (K F : SimpleGraph V) (x y : V) (d w : V → V → Ink) :=
  ∀ ⦃i j⦄, (K \ F).Reachable x i → F.Adj i j → (d i j).2 ≠ (d x y).2 → w i j = w j i

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem quiet_of_avoid (t : Sides K R (Cap.wall K H x) w)
    (f : Local.Full K F) (no : ¬ ∃ i j, Pierces K F H x y d i j) :
    Quiet K F x y d w := by
  intro i j z e c
  rw [← ink_zero,t.edge (f.sub e),Cap.wall_val (f.sub e)]
  by_cases a : (K \ H).Reachable x i
  · have b : H.Adj i j := by
      by_contra h
      exact no ⟨_,_,z,e,c,a,f.sub e,h⟩
    simp [a,inkOff,b]
  simp [a]

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem toggle (s : Sides K R (Cap.wall K F x) d)
    (z : (K \ F).Reachable x i) (e : (K \ F).Adj i j) : (d i j).2 ≠ (d j i).2 := by
  have a := s.edge e.1
  rw [Cap.wall_val e.1,ite_eq_left z,inkOff,ite_eq_right
    (show s(i,j) ∉ F.edgeSet from e.2)] at a
  exact (show ∀ u v : Ink, u + v = (0,1) → u.2 ≠ v.2 by decide +kernel) _ _ a

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem quiet_turn (s : Sides K R (Cap.wall K F x) d) (t : Sides K R (Cap.wall K H x) w)
    (a : Quiet K F x y d w) (z : (K \ F).Reachable x i) (e : K.Adj i j)
    (u : (d i j).2 ≠ (d x y).2) (v : (d i (R i j)).2 ≠ (d x y).2) :
    w i j = w i (R i j) := by
  rw [s.glue e] at v
  rw [t.glue e]
  apply a z _ u
  by_contra off
  exact toggle s z ⟨e,off⟩
    ((show ∀ l m c : F2, l ≠ c → m ≠ c → l = m by decide +kernel) _ _ _ u v)

omit [DecidableEq V] in
include g in
theorem same_inside (r : Rho K R) (s : Sides K R (Cap.wall K F x) d)
    (t : Sides K R (Cap.wall K H x) w) (a : Quiet K F x y d w)
    (z : (K \ F).Reachable x i) (e : K.Adj i j) (b : K.Adj i k)
    (u : (d i j).2 ≠ (d x y).2) (v : (d i k).2 ≠ (d x y).2) :
    w i j = w i k := by
  have h := r.three g e
  rcases list_three g e (r.near e) (r.near (r.near e)) (r.away e).symm h.1.symm
    h.2.1.symm k b with rfl|rfl|l
  · rfl
  · exact quiet_turn s t a z e u v
  have q : R i k = j := by rw [l]; exact h.2.2
  exact ((quiet_turn s t a z b v (by rwa [q])).trans (by rw [q])).symm

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
