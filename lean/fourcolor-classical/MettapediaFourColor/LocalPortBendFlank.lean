import MettapediaFourColor.LocalPortBendRemoved

/-!
# The two genuine edges at a flank

One edge of the crossing face is known to be exterior. Because
this face misses the interface, its whole rim misses the patch.
Both spokes at the shared edge therefore remain in the exterior.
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

include sphere g ring in
theorem incident (off : x ∉ Set.range (left D ∘ d)) (adj : (Outside D S).Adj x y)
    (flank : Flank D x y k) : (Outside D S).Adj k x ∧ (Outside D S).Adj k y := by
  obtain ⟨_,m,kept,atX,_⟩ := adj
  obtain ⟨e,base,side,place⟩ := flank
  have far := avoids ring off atX kept base
  have first : ¬ S e.fst := by
    intro here
    obtain ⟨i,eq⟩ := ring.onto e here far
    exact off ⟨i,(congrArg (left D) eq).trans base⟩
  have kx := outside_link (S := S) (e := e) sphere (fun t => far t.2)
  rw [base,side] at kx
  refine ⟨kx.symm,?_⟩
  rcases place with p|p
  · have t := outside_link (S := S) (e := spoke D e) sphere (fun r => far r.1)
    rw [beside,behind sphere g,p,side] at t
    exact t.symm
  have link := outside_link (S := S) (e := advance D e.symm) sphere
    (fun r => first ((congrArg S (Dual.ends (D := D) e.symm).1).mp r.1))
  rw [advance_left,p] at link
  rw [show left D e.symm = k from side] at link
  exact link

include sphere g ring in
theorem seven_wheel (five : CyclicallyFiveEdgeConnected G)
    (off : x ∉ Set.range (left D ∘ d)) (adj : (Outside D S).Adj x y)
    (seven : ShortFaces.size D.toRotationSystem x = 7) :
    ∃ r : Fin 7 → Face D, Wheel (Outside D S) x r := by
  obtain ⟨_,m,kept,atX,_⟩ := adj
  obtain ⟨r,R,_⟩ := index atX (show (Dual.rim D x).card = 7 from seven)
  exact ⟨_,extract sphere g ring five off atX kept R⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
