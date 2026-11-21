import MettapediaFourColor.OriginalWheelSourceImage
import MettapediaFourColor.NativeSourceConnectedShore
import MettapediaFourColor.SourceCoreLink

/-!
# Original wheel geometry supplies connected fibres and two source shores

The only nonsingleton initial fibre is the actual connected wheel cluster.
The exact source graph image then gives both connected source shores at
any continued native core, whenever the supplied reduction preserves its
connected fibres. Complete exterior adjacency is retained as well.
-/
namespace FourColor.OriginalWheelConnectedFibres
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))
  (F : CoreWheelNormalization.Form rotation geometry d degree profile even)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "L" => NativeWheelCurvature.labels rotation geometry d degree profile even F sphere
local notation "R" => NativeTriangularRealization.rotation F outer
local notation "q" =>
  OriginalWheelSourceImage.quotient rotation geometry d degree profile even F sphere

def coreVertex : Orbit F.map.node := (L).symm (CoreWheelRemote.quotient P (P).hub)
local notation "c" => coreVertex rotation geometry d degree profile even F sphere

theorem onto : Function.Surjective q :=
  (L).symm.surjective.comp (JointWheelQuotient.quotient_surjective
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P))

theorem single_core : SourceConnectedFibres.SingleCore q c := by
  intro u v same
  have labels : CoreWheelRemote.quotient P u = CoreWheelRemote.quotient P v :=
    (L).symm.injective same
  rcases CoreWheelRemote.single_core P u v labels with equal | atHub
  · exact Or.inl equal
  · exact Or.inr (congrArg (L).symm atHub)

theorem connected_fibres : SourceConnectedFibres.Connected G q := by
  apply SourceConnectedFibres.of_single_core G q c
    (single_core rotation geometry d degree profile even F sphere)
  have region : {v | q v = c} = (P).cluster := by
    ext v
    exact OriginalWheelSourceImage.core_fibre rotation geometry d degree profile even
      F sphere c ((L).apply_symm_apply _) v
  rw [region]
  exact (P).cluster_connected.preconnected

include outer in
theorem shores : (G.induce {v | q v = c}).Connected ∧
    (G.induce {v | q v ≠ c}).Connected :=
  NativeSourceConnectedShore.both R (NativeTriangularRealization.geometry F outer) G q
    (OriginalWheelSourceImage.graph rotation geometry d degree profile even F outer sphere)
    (onto rotation geometry d degree profile even F sphere)
    (connected_fibres rotation geometry d degree profile even F sphere) c

theorem continued_shores (B : NativeSourceNormalization.Form R) :
    (G.induce {v | (B.quotient ∘ q) v = B.core}).Connected ∧
      (G.induce {v | (B.quotient ∘ q) v ≠ B.core}).Connected := by
  have image := OriginalWheelSourceImage.continued rotation geometry d degree profile even
    F outer sphere B
  have ontoB : Function.Surjective B.quotient := fun v => ⟨B.vertexMap v,B.retained v⟩
  have fibres : SourceConnectedFibres.Connected G (B.quotient ∘ q) := by
    apply SourceConnectedFibres.comp G q
      (connected_fibres rotation geometry d degree profile even F sphere) B.quotient
    rw [OriginalWheelSourceImage.graph rotation geometry d degree profile even F outer sphere]
    exact B.connected_fibres
  exact NativeSourceConnectedShore.both B.map B.geometry G (B.quotient ∘ q) image
    (ontoB.comp (onto rotation geometry d degree profile even F sphere)) fibres B.core

theorem continued_boundary (B : NativeSourceNormalization.Form R)
    (marked : B.quotient c = B.core) (simple : NativeSimpleCore.Simple B.map) :
    ∃ k, k + 3 = EulerianSphere.degree B.map B.core ∧
      ∃ h : cycleGraph (k + 3) →g G, Function.Injective h ∧
        ∀ v, ((B.quotient ∘ q) v ≠ B.core ∧
          ∃ u, (B.quotient ∘ q) u = B.core ∧ G.Adj u v) ↔ ∃ i, h i = v := by
  have ontoB : Function.Surjective B.quotient := fun v => ⟨B.vertexMap v,B.retained v⟩
  have onto : Function.Surjective (B.quotient ∘ q) := ontoB.comp
    (onto rotation geometry d degree profile even F sphere)
  have image := OriginalWheelSourceImage.continued rotation geometry d degree profile even
    F outer sphere B
  have single := SourceConnectedFibres.single_comp q c
    (single_core rotation geometry d degree profile even F sphere) B.quotient B.core
    B.single_core marked
  exact SourceCoreLink.at_core B.map B.geometry simple G (B.quotient ∘ q) onto image B.core
    (B.minimum B.core) single

end
end FourColor.OriginalWheelConnectedFibres

#check FourColor.OriginalWheelConnectedFibres.continued_boundary
