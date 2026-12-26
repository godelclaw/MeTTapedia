import MettapediaFourColor.LocalPortBendEscape
import MettapediaFourColor.LocalPortChamberBlock
import MettapediaFourColor.ActualDualRotation
import Mettapedia.GraphTheory.FourColor.GoertzelV24CyclicFiveFaceIntersections

/-!
# Reading a full wheel in the actual six-port exterior

Cyclic edge connectivity supplies uniqueness of a shared edge.
Advance around the face. The spoke between successive darts gives
an exterior edge between successive neighbours. At a shared edge,
the predecessor on one side is the successor on the other.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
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

variable {S : V → Prop} (ring : PortRing D S d) {b c : Face D → F2}

variable {x y k : Face D} {a : Bool}

variable {n' : ℕ} [NeZero n'] {e : Fin n' → G.Dart}

structure Wheel {W : Type} (H : SimpleGraph W) (x : W) (v : Fin n' → W) : Prop where
  inj : Function.Injective v
  base : ∀ i, H.Adj x (v i)
  next : ∀ i, H.Adj (v i) (v (i+1))
  cover : ∀ j, H.Adj x j → ∃ i, v i = j

open GoertzelV24CyclicFiveFaceIntersections

include sphere g ring in
theorem extract (five : CyclicallyFiveEdgeConnected G)
    (off : x ∉ Set.range (left D ∘ d)) (atX : left D m = x)
    (kept : ¬ (S m.fst ∧ S m.snd)) (cy : Cycle D x e) :
    Wheel (Outside D S) x (outer D ∘ e) := by
  have two := BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere
  have uniq := pairwiseUniqueSharedInteriorEdges_of_cyclicallyFiveEdgeConnected D two g.conn
      sphere.spherical sphere.vertexRotationCyclic five
  refine ⟨?_,?_,?_,?_⟩
  · intro i j eq
    exact cy.inj ((ActualDualRotation.darts D.toRotationSystem two uniq).injective
      (SimpleGraph.Dart.ext _ _ (Prod.ext ((cy.mem i).trans (cy.mem j).symm) eq)))
  · intro i
    have adj := outside_link (S := S) (e := e i) sphere
      (fun h => avoids ring off atX kept (cy.mem i) h.2)
    rwa [cy.mem] at adj
  · intro i
    have adj := outside_link (S := S) (e := spoke D (e i)) sphere
      (fun h => avoids ring off atX kept (cy.mem i) h.1)
    rw [beside,behind sphere g,cy.next] at adj
    exact adj.symm
  rintro j ⟨_,f,_,base,last⟩
  obtain ⟨i,rfl⟩ := cy.onto f ((on_rim _).mpr base)
  exact ⟨i,last⟩

include sphere g in
theorem preceding (m : G.Dart) :
    outer D (advance D (advance D m).symm) = outer D m := by
  have eq : spoke D m = advance D (advance D m).symm := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · exact ((Dual.ends _).1.trans (Dual.ends m).1).symm
    rw [(Dual.ends _).2]
    change back (around D) m.snd m.fst = around D (advance D m).fst (advance D m).snd
    rw [(Dual.ends m).1,(Dual.ends m).2]
    rfl
  rw [← eq,behind sphere g]


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
