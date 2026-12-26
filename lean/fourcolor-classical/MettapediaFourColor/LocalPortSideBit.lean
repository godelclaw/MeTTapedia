import MettapediaFourColor.LocalPortSidePaint
import MettapediaFourColor.LocalPortLowReserve

/-!
# An edge bit from the two side faces

The sides of an edge in the facial dual are the faces at the
two ends of the primal edge. Reversing the orientation exchanges
the sides. Cyclic five-edge connectivity makes the bit independent
of a dart representing the dual edge.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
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

variable {A : Face D → Prop} {a : Face D → F2}

def mark (D : Data G) (a : Face D → F2) (m : G.Dart) :=
  a (outer D (advance D m)) + a (outer D (advance D m.symm))

theorem mark_swap (m : G.Dart) : mark D a m = mark D a m.symm :=
  add_comm _ _

def tag (D : Data G) (a : Face D → F2) (x y : Face D) : F2 :=
  if e : (dualGraph D).Adj x y then mark D a (Classical.choose e.2) else 0

include sphere in
theorem link (m : G.Dart) : (dualGraph D).Adj (left D m) (outer D m) :=
  outside_link (S := fun _ => False) sphere (by simp)

open GoertzelV24CyclicFiveFaceIntersections

include sphere g in
theorem reads (five : CyclicallyFiveEdgeConnected G) (m : G.Dart) :
    tag D a (left D m) (outer D m) = mark D a m := by
  rw [tag,dite_eq_left (link sphere m)]
  have spec := Classical.choose_spec (link sphere m).2
  have two := BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere
  have uniq := pairwiseUniqueSharedInteriorEdges_of_cyclicallyFiveEdgeConnected D two g.conn
    sphere.spherical sphere.vertexRotationCyclic five
  apply congrArg (mark D a)
  exact (ActualDualRotation.darts D.toRotationSystem two uniq).injective
    (SimpleGraph.Dart.ext _ _ (Prod.ext spec.2.1 spec.2.2))

include sphere g in
theorem symmetry (five : CyclicallyFiveEdgeConnected G) (e : (dualGraph D).Adj x y) :
    tag D a x y = tag D a y x := by
  obtain ⟨_,l,_,rfl,rfl⟩ := e
  exact (reads sphere g five l).trans (mark_swap l |>.trans (reads sphere g five l.symm).symm)

include sphere g in
theorem consecutive (l : G.Dart) :
    (dualGraph D).Adj (outer D l) (outer D (advance D l)) := by
  have h := (link sphere (spoke D l)).symm
  rwa [behind sphere g,beside] at h

include sphere g in
theorem read_cycle {k : ℕ} [NeZero k] {d : Fin k → G.Dart}
    (cy : Cycle D x d) (i : Fin k) :
    mark D a (d i) = a (outer D (d (i+1))) + a (outer D (d (i-1))) := by
  have prev := preceding sphere g (d (i-1))
  rw [cy.next,sub_add_cancel] at prev
  rw [mark,prev,cy.next]

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
