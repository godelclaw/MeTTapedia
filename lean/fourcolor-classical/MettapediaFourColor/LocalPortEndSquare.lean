import MettapediaFourColor.LocalPortEndPair
import Mettapedia.GraphTheory.FourColor.GoertzelV24MinimalDualFourCycleClassification

/-!
# Four-cycles on a cyclically five-connected sphere

Specialize the dual cycle separator to a square using the same walk
as in the corridor classification. The source here needs no minimality
or noncolourability assumption.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

namespace EndPiece

open GoertzelV24DualPathTransversal GoertzelV24FaceDualConnectedness
open GoertzelV24MinimalDualFourCycleClassification GoertzelV24CubicSmallBoundaryCycle
open GoertzelV24DualCycleSeparator
local instance edgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq


abbrev faces (D : Data G) :=
  interiorDualGraph (orbitFaceBoundary D.toRotationSystem) Finset.univ

abbrev place (D : Data G) (x : Face D) :
    AmbientFace (Finset.univ : Finset (Face D)) := ⟨x,Finset.mem_univ _⟩

theorem side : (dualGraph D).Adj x y ↔ (faces D).Adj (place D x) (place D y) := by
  let R := D.toRotationSystem
  constructor
  · rintro ⟨ne,l,_,rfl,rfl⟩
    exact interiorDualGraph_adj_of_mem_faceBoundary_of_mem_faceBoundary_of_ne_of_count_le_two
      _ _ (orbitFace_incidence_le_two R) ne (LowFaces.incidence l).1 (LowFaces.incidence l).2
  rintro ⟨ne,e,_,a,b⟩
  obtain ⟨i,u,w⟩ := (mem_orbitFaceBoundary_iff R x e).mp a
  obtain ⟨j,h,k⟩ := (mem_orbitFaceBoundary_iff R y e).mp b
  have v := (mem_orbitFaceDarts_iff R x i).mp u
  have z := (mem_orbitFaceDarts_iff R y j).mp h
  rcases R.edge_fiber_two_cases w k with eq | eq
  · exact (ne (v.symm.trans (eq ▸ z))).elim
  rw [eq] at z
  exact ⟨ne,i,by simp,v,z⟩

include sphere g in
theorem diagonal (five : CyclicallyFiveEdgeConnected G)
    (xy : (dualGraph D).Adj x y) (yz : (dualGraph D).Adj y z)
    (zu : (dualGraph D).Adj z u) (ux : (dualGraph D).Adj u x)
    (xz : x ≠ z) (yu : y ≠ u) : (dualGraph D).Adj x z ∨ (dualGraph D).Adj y u := by
  have a := side.mp xy
  have b := side.mp yz
  have c := side.mp zu
  have d := side.mp ux
  let W := dualFourCycleWalk D a b c d
  have hw : W.IsCycle := dualFourCycleWalk_isCycle D a b c d
    (fun h => xz (congrArg Subtype.val h)) (fun h => yu (congrArg Subtype.val h))
  have two := BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere
  have rot := sphere.vertexRotationCyclic
  have unique := CyclicFiveDualTriangle.unique D five sphere.spherical two g.conn rot
  have cut := not_connected_deleteEdges_dualWalkPrimalCut_of_isCycle D two
    (orbitFaceInteriorDual_connected _ sphere.spherical.cubic sphere.primalConnected rot)
    g.conn sphere.spherical unique W hw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,l,r,i,_,_,_,_,ch,hl,hr⟩ :=
    exists_primalCut_adjacent_pair_collar_with_opposite_walk_chord_of_isCycle_of_length_eq_four
      D (fun v => (degree_instance_independent v _ _).trans (g.cubic v)) g.conn five rot
      two unique W hw (by simp [W]) cut
  have adj := (SimpleGraph.Walk.isChord_sym2Mk.mp ch).1
  have len : i.val < 4 := by simpa [W] using i.isLt
  have opposite : (finRotate W.length (finRotate W.length i)).val = (i.val+2)%4 := by
    simp only [finRotate_apply, Fin.val_add, Fin.val_one']
    simp [W]
  rw [opposite] at hr
  rw [← hl,← hr] at adj
  rw [side,side]
  interval_cases h : i.val
  · exact .inl (by simpa [W,dualFourCycleWalk,h] using adj)
  · exact .inr (by simpa [W,dualFourCycleWalk,h] using adj)
  · exact .inl (by simpa [W,dualFourCycleWalk,h] using adj.symm)
  exact .inr (by simpa [W,dualFourCycleWalk,h] using adj.symm)

end EndPiece


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
