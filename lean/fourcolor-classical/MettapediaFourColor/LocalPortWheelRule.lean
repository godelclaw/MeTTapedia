import MettapediaFourColor.LocalPortWheelDivision
import MettapediaFourColor.ReferenceSixStarSupply
import MettapediaFourColor.TriangularRotationSphere

/-!
# Supplying a single joint exterior by reference minimality

The induction principle applies to each geometrically specified
selection. One choice, made before any colour is observed, suffices
for an exclusion. The choice need not cover any other wheel.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance shellEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance shellAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance shellNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance shellFaces : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

theorem supply (x : OrbitFace (original A small pt).toRotationSystem) :
    Supply (dualGraph A small pt) x := by
  let D := original A small pt
  let sm := native A small pt
  let geo := Native.geometry D sm
  have sph := TriangularRotationSphere.of_curvature (rotation D sm) geo.triangular
    (EvenWheelExteriorConnected.ambient_connected D sm) geo.cyclic
    (ReferenceSixStarSupply.curvature A small pt)
  intro S s
  obtain ⟨good,strict,project⟩ := smaller geo sph s
  exact project (small.minimal _ good (strict.trans_eq (dart_count A small pt)))

theorem rule {n k : ℕ} [NeZero k] (L : Layout n k) (ord : L.Ordered)
    {T : Set (Index n)} (allow : L.Allowed T) (solve : L.Solves T)
    (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = n + 5)
    (profile : ∀ i : Index n, (dualGraph A small pt).degree
      (petal (rotation (original A small pt) (native A small pt)) d (-i)) = L.width i + 4) :
    False :=
  Native.finish (original A small pt) (native A small pt) L d degree profile ord allow solve
    (supply A small pt d.fst)

end
end FourColor.Augment.Local.Port.Wheel
