import MettapediaFourColor.LocalPortLowFaces
import Mettapedia.GraphTheory.FourColor.CyclicFiveDualTriangle

/-!
# A shared neighbour of two pentagons is an end face

Use the cyclic cut theorem on the actual three separating edges.
This excludes a third face attached farther down the rim.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.LowFaces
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

open Layer.Bend
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

open GoertzelV24FaceDualConnectedness

theorem incidence (l : G.Dart) :
    D.toRotationSystem.edgeOf l ∈ orbitFaceBoundary D.toRotationSystem (left D l) ∧
    D.toRotationSystem.edgeOf l ∈ orbitFaceBoundary D.toRotationSystem (outer D l) := by
  refine ⟨edgeOf_mem_orbitFaceBoundary_dartOrbitFace _ _,?_⟩
  have eq : D.toRotationSystem.edgeOf l.symm = D.toRotationSystem.edgeOf l :=
    D.toRotationSystem.edge_alpha l
  rw [← eq]
  exact edgeOf_mem_orbitFaceBoundary_dartOrbitFace D.toRotationSystem l.symm

include sphere g in
theorem near (five : CyclicallyFiveEdgeConnected G)
    (xz : (dualGraph D).Adj (left D m) z) (yz : (dualGraph D).Adj (outer D m) z) :
    ∃ n : G.Dart, left D n = left D m ∧ outer D n = z ∧
      ∃ t, t ∈ s(m.fst,m.snd) ∧ t ∈ s(n.fst,n.snd) := by
  obtain ⟨ne,n,_,a,rfl⟩ := xz
  obtain ⟨ne',l,_,u,w⟩ := yz
  have two := BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere
  have atN := incidence (D := D) n
  have atL := incidence (D := D) l
  have atM := incidence (D := D) m
  rw [a] at atN
  rw [u,w] at atL
  obtain ⟨t,tm,_,tn⟩ := CyclicFiveDualTriangle.common_vertex D
    (fun v => (degree_instance_independent v _ _).trans (g.cubic v)) five sphere.spherical
    two g.conn sphere.vertexRotationCyclic _ _ _ (two m) ne' ne.symm _ _ _
    atM.1 atM.2 atL.1 atL.2 atN.2 atN.1
  exact ⟨n,a,rfl,t,tm,tn⟩

include sphere g in
theorem cap (five : CyclicallyFiveEdgeConnected G)
    (xy : (lows D).Adj (left D m) (outer D m))
    (xz : (dualGraph D).Adj (left D m) z) (yz : (dualGraph D).Adj (outer D m) z) :
    z = outer D (advance D m) ∨ z = outer D (advance D m.symm) := by
  obtain ⟨v,x,y,b⟩ := Barrier.octagon g sphere m xy.2.1 xy.2.2
  obtain ⟨n,a,rfl,t,tm,tn⟩ := near sphere g five xz yz
  have eq : m = dart b.top.mi := SimpleGraph.Dart.ext _ _ (Prod.ext y.symm x.symm)
  subst m
  rcases (Chamber.pentagon b.top n).mp a with rfl|rfl|rfl|rfl|rfl
  · exact (yz.ne rfl).elim
  · left; rw [turn b.top.mi b.top.ij b.top.ri]
  · rcases Sym2.mem_iff.mp tm with rfl|rfl <;> rcases Sym2.mem_iff.mp tn with h|h <;>
      exact False.elim (by have := v.injective h; revert this; decide)
  · rcases Sym2.mem_iff.mp tm with rfl|rfl <;> rcases Sym2.mem_iff.mp tn with h|h <;>
      exact False.elim (by have := v.injective h; revert this; decide)
  right
  have ep := preceding sphere g (dart b.top.lm)
  rw [turn b.top.lm b.top.mi b.top.rm] at ep
  exact ep.symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.LowFaces
