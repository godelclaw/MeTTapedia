import MettapediaFourColor.LocalPortJunctionFlip
import MettapediaFourColor.LocalPortSideCentres

/-!
# Reading a junction network from the embedded sphere

The first pair of colours must touch every primal vertex.
Faces in the second pair can now include arbitrary junctions.
The other remaining faces are pentagons.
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

structure Frame (D : Data G) (A S : Face D → Prop) (a : Face D → F2) : Prop where
  low : ∀ i, ¬ A i → ¬ S i → small D i
  meets : ∀ m : G.Dart, ¬ A (left D m) → ¬ A (outer D m) → A (outer D (advance D m))
  proper : OnPart (dualGraph D) A a

include sphere g in
theorem network (five : CyclicallyFiveEdgeConnected G) (fr : Frame D A S a) :
    Network (rest (dualGraph D) A) S (tag D a) := by
  refine ⟨fun _ _ h => symmetry sphere g five h.1,?_⟩
  intro i j k off e f eq
  have rev := (symmetry (a := a) sphere g five e.1).symm.trans eq
  obtain ⟨_,l,_,s,t⟩ := e.1.symm
  obtain ⟨_,m,_,u,w⟩ := f.1
  have same := (reads (a := a) sphere g five l).symm.trans
    ((show tag D a (left D l) (outer D l) = tag D a (left D m) (outer D m) by
      rwa [s,t,u,w]).trans (reads sphere g five m))
  have back := turn_at sphere g (by rw [s]; exact fr.low j e.2.2 off)
    fr.meets fr.proper (by rw [s]; exact e.2.2)
    (by rw [t]; exact e.2.1) (u.trans s.symm) (by rw [w]; exact f.2.2) same
  exact t.symm.trans ((congrArg (outer D) back.symm).trans w)


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
