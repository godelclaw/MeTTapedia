import MettapediaFourColor.OriginalWheelRegionDensity
import MettapediaFourColor.SourceBoundaryColouring

/-!
# A marked wheel continuation can independently colour its original source

The actual wheel source map supplies the complete graph image, connected
fibres, singleton exterior fibres and both region-size guards. If its
simple continued core has too few odd neighbours, the joint dual-shore
construction colours the original graph directly. No native colouring or
strict induction hypothesis is assumed.
-/
namespace FourColor.OriginalWheelBoundaryColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree₀ : G.degree d.fst = n + 5)
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))
  (F : CoreWheelNormalization.Form rotation geometry d degree₀ profile even)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
local notation "R" => NativeTriangularRealization.rotation F outer
local notation "q" =>
  OriginalWheelSourceImage.quotient rotation geometry d degree₀ profile even F sphere
local notation "c" =>
  OriginalWheelConnectedFibres.coreVertex rotation geometry d degree₀ profile even F sphere

theorem supplied (B : NativeSourceNormalization.Form R)
    (marked : B.quotient c = B.core) (simple : NativeSimpleCore.Simple B.map)
    (large : 7 ≤ degree B.map B.core)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (deficit : degree B.map B.core +
      (SourceParityLocalization.boundaryOdd B.map B.core).card <
        (NativeCoreParity.oddOutside B.map B.core).card) : G.Colorable 4 := by
  have originalImage := OriginalWheelSourceImage.graph rotation geometry d degree₀ profile
    even F outer sphere
  have originalFibres := OriginalWheelConnectedFibres.connected_fibres rotation geometry d
    degree₀ profile even F sphere
  have originalOnto := OriginalWheelConnectedFibres.onto rotation geometry d degree₀ profile
    even F sphere
  have originalSingle := OriginalWheelConnectedFibres.single_core rotation geometry d
    degree₀ profile even F sphere
  have ontoB : Function.Surjective B.quotient := fun v => ⟨B.vertexMap v,B.retained v⟩
  have fibres : SourceConnectedFibres.Connected G (B.quotient ∘ q) := by
    apply SourceConnectedFibres.comp G q originalFibres B.quotient
    rw [originalImage]
    exact B.connected_fibres
  have single := SourceConnectedFibres.single_comp q c originalSingle B.quotient B.core
    B.single_core marked
  have sourceImage := OriginalWheelSourceImage.continued rotation geometry d degree₀ profile
    even F outer sphere B
  have coreLarge := OriginalWheelRegionDensity.core_large rotation geometry d degree₀ profile
    even F outer sphere B marked
  have exteriorLarge := OriginalWheelRegionDensity.exterior_large rotation geometry d degree₀
    profile even F outer sphere B marked simple large
  apply SourceBoundaryColouring.colourable_of_deficit rotation sphere
    (fun v => by
      rcases degrees v with five | six
      · exact Or.inl ((SimpleGraph.degree_instance_independent v _ _).trans five)
      · exact Or.inr ((SimpleGraph.degree_instance_independent v _ _).trans six))
    B.map B.core B.geometry simple (B.quotient ∘ q) (ontoB.comp originalOnto) sourceImage
    single fibres coreLarge exteriorLarge deficit

theorem core_eight (B : NativeSourceNormalization.Form R)
    (marked : B.quotient c = B.core) (simple : NativeSimpleCore.Simple B.map)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (coreDegree : degree B.map B.core = 8)
    (few : (SourceParityLocalization.boundaryOdd B.map B.core).card ≤ 3)
    (full : (NativeCoreParity.oddOutside B.map B.core).card = 12) : G.Colorable 4 :=
  supplied rotation geometry d degree₀ profile even F outer sphere B marked simple (by omega)
    degrees (by omega)

end
end FourColor.OriginalWheelBoundaryColouring

#check FourColor.OriginalWheelBoundaryColouring.supplied
#check FourColor.OriginalWheelBoundaryColouring.core_eight
