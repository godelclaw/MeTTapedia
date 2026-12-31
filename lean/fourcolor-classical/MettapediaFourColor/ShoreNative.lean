import MettapediaFourColor.ShoreGeometry
import MettapediaFourColor.LocalPortWheelRule

/-!
# Every two-sided contraction in the reference induction
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shores
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence
open ReferenceEvenWheelExclusion (original native dualGraph dart_count)
open MinimalExceptionalEmbedding (rotation)
open SingleClusterCarrier (carrier Dart Q)
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

variable {K : Set (OrbitFace (original A small pt).toRotationSystem)}

theorem supplied (s : Split (dualGraph A small pt) K) :
    ∃ C : ((dualGraph A small pt).map (Q K)).Coloring Color,
      Side (dualGraph A small pt) Kᶜ (PhysicalKempeBoundary.palette ∘ C ∘ Q K)
        (PhysicalKempeBoundary.palette (C none)) := by
  let D := original A small pt
  let sm := native A small pt
  let R := rotation D sm
  let geo := Wheel.Native.geometry D sm
  let tri := geo.triangular
  have sph := TriangularRotationSphere.of_curvature R tri
    (EvenWheelExteriorConnected.ambient_connected D sm) geo.cyclic
    (ReferenceSixStarSupply.curvature A small pt)
  let X := carrier R tri K
  let : Fintype (Dart (G := dualGraph A small pt) K) := Fintype.ofFinite _
  obtain ⟨adm,strict⟩ := smaller R tri sph s
  obtain ⟨k,good⟩ := small.minimal X.dual adm (strict.trans_eq (dart_count A small pt))
  obtain ⟨C,_,ok⟩ := decode R tri sph s k
    ((Hypermap.coloring_dual_iff k).mp good)
  exact ⟨C,ok⟩

theorem two_sides (s : Split (dualGraph A small pt) K) :
    ∃ q p a b, Side (dualGraph A small pt) K q a ∧
      Side (dualGraph A small pt) Kᶜ p b := by
  obtain ⟨P,r⟩ := supplied A small pt s
  obtain ⟨Q,l⟩ := supplied A small pt s.turn
  rw [compl_compl] at l
  exact ⟨_,_,_,_,l,r⟩

theorem refuses {r : OrbitFace (original A small pt).toRotationSystem → Ink}
    (c : Vertex.Proper (dualGraph A small pt) r) : False := by
  apply ActualDualContract.not_colorable (original A small pt) (native A small pt)
  refine ⟨fun d => PhysicalKempeBoundary.palette.symm (r d.fst), ?_, ?_⟩
  · intro d same
    exact c d.adj (PhysicalKempeBoundary.palette.symm.injective same.symm)
  · intro d
    exact congrArg (PhysicalKempeBoundary.palette.symm ∘ r)
      ((rotation (original A small pt) (native A small pt)).vertexRotation_fst d)

theorem pressure {p q : OrbitFace (original A small pt).toRotationSystem → Ink}
    {a b : Ink} (l : Side (dualGraph A small pt) K q a)
    (r : Side (dualGraph A small pt) Kᶜ p b) :
    Crowded (contacts (dualGraph A small pt) K p q) b ∨
    Crowded (flip (contacts (dualGraph A small pt) K p q)) a :=
  (stuck_iff l r).mp fun ⟨_,c⟩ => refuses A small pt c

end
end FourColor.Augment.Local.Port.Dual.Moment.Shores
