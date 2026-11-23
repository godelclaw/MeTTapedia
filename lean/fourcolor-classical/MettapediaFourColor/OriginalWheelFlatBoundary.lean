import MettapediaFourColor.WheelFlatSourcePerimeter
import MettapediaFourColor.FlatSourceBoundaryBudget
import MettapediaFourColor.OriginalWheelConnectedFibres

/-!
# Actual continued wheel quotients cannot have a flat saturated source core

The marked original cluster remains in the actual source fibre. Connected
source shores supply its lattice development and original boundary at least
thirty. Exact source/native counting then forces native core degree at least
eighteen, outside every remaining simple saturated case.
-/
namespace FourColor.OriginalWheelFlatBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition ReferenceRotationRealization EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  (d : G.Dart) (degree₀ : G.degree d.fst = 6)
  (profile : ∀ i : EvenWheelBoundaryReading.Index 1,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even 6)
  (F : CoreWheelNormalization.Form rotation geometry d degree₀ profile even)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree₀ profile even
local notation "L" => NativeWheelCurvature.labels rotation geometry d degree₀ profile even F sphere
local notation "R" => NativeTriangularRealization.rotation F outer
local notation "q" =>
  OriginalWheelSourceImage.quotient rotation geometry d degree₀ profile even F sphere
local notation "c" =>
  OriginalWheelConnectedFibres.coreVertex rotation geometry d degree₀ profile even F sphere

theorem contains (B : NativeSourceNormalization.Form R) (marked : B.quotient c = B.core)
    (v : V) (member : v ∈ (P).cluster) : (B.quotient ∘ q) v = B.core := by
  have original := (OriginalWheelSourceImage.core_fibre rotation geometry d degree₀ profile
    even F sphere c ((L).apply_symm_apply _) v).mpr member
  exact (congrArg B.quotient original).trans marked

theorem perimeter (B : NativeSourceNormalization.Form R) (marked : B.quotient c = B.core)
    (flat : ∀ v, (B.quotient ∘ q) v = B.core → G.degree v = 6) :
    30 ≤ Fintype.card (BoundaryDart rotation.toRotationSystem
      (fun v => (B.quotient ∘ q) v = B.core)) := by
  have shores := OriginalWheelConnectedFibres.continued_shores rotation geometry d degree₀
    profile even F outer sphere B
  apply WheelFlatSourcePerimeter.supplied rotation sphere geometry d degree₀ profile
    (fun v => (B.quotient ∘ q) v = B.core) flat
  · exact contains rotation geometry d degree₀ profile even F outer sphere B marked
      d.fst (P).hub_mem_cluster
  · intro i
    exact contains rotation geometry d degree₀ profile even F outer sphere B marked
      _ ((P).petal_mem_cluster i)
  · intro i
    exact contains rotation geometry d degree₀ profile even F outer sphere B marked _
      ((P).hat_mem_cluster
        (CoreWheelEntry.hat_member rotation geometry d degree₀ profile even i))
  · exact shores.1
  · exact shores.2

theorem core_lower (B : NativeSourceNormalization.Form R) (marked : B.quotient c = B.core)
    (simple : NativeSimpleCore.Simple B.map)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (flat : ∀ v, (B.quotient ∘ q) v = B.core → G.degree v = 6) :
    18 ≤ degree B.map B.core := by
  have originalOnto := OriginalWheelConnectedFibres.onto rotation geometry d degree₀ profile
    even F sphere
  have originalSingle := OriginalWheelConnectedFibres.single_core rotation geometry d
    degree₀ profile even F sphere
  have ontoB : Function.Surjective B.quotient := fun v => ⟨B.vertexMap v,B.retained v⟩
  have single := SourceConnectedFibres.single_comp q c originalSingle B.quotient B.core
    B.single_core marked
  have image := OriginalWheelSourceImage.continued rotation geometry d degree₀ profile even
    F outer sphere B
  exact FlatSourceBoundaryBudget.lower rotation sphere
    (fun v => by
      rcases degrees v with five | six
      · exact Or.inl ((SimpleGraph.degree_instance_independent v _ _).trans five)
      · exact Or.inr ((SimpleGraph.degree_instance_independent v _ _).trans six))
    B.map B.core B.geometry simple (B.quotient ∘ q) (ontoB.comp originalOnto) image single
    (fun v member => (SimpleGraph.degree_instance_independent v _ _).trans (flat v member))
    (perimeter rotation geometry d degree₀ profile even F outer sphere B marked flat)

theorem no_residual (B : NativeSourceNormalization.Form R) (marked : B.quotient c = B.core)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (flat : ∀ v, (B.quotient ∘ q) v = B.core → G.degree v = 6)
    (odd : (NativeCoreParity.oddOutside B.map B.core).card ≤ 12)
    (remaining : NativeSimpleSaturatedFrontier.Residual B.map B.core) : False := by
  have lower := core_lower rotation geometry d degree₀ profile even F outer sphere B marked
    remaining.simple degrees flat
  obtain ⟨_,bound,_,account⟩ := NativeSimpleSaturatedFrontier.remaining_cases B.map B.core
    B.geometry odd remaining
  omega

theorem residual_absorbs_pentagon (B : NativeSourceNormalization.Form R)
    (marked : B.quotient c = B.core)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (odd : (NativeCoreParity.oddOutside B.map B.core).card ≤ 12)
    (remaining : NativeSimpleSaturatedFrontier.Residual B.map B.core) :
    ∃ v, (B.quotient ∘ q) v = B.core ∧ G.degree v = 5 := by
  by_contra absent
  apply no_residual rotation geometry d degree₀ profile even F outer sphere B marked
    degrees _ odd remaining
  intro v member
  rcases degrees v with five | six
  · exact False.elim (absent ⟨v,member,five⟩)
  · exact six

end

section Presentation

noncomputable section
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] [loc : G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  (d : G.Dart) (degree₀ : G.degree d.fst = 6)
  (profile : ∀ i : EvenWheelBoundaryReading.Index 1,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even 6)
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

/-- Transport the flat-boundary exclusion to the caller's finite neighbourhoods. -/
theorem no_residual_for (B : NativeSourceNormalization.Form R) (marked : B.quotient c = B.core)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (flat : ∀ v, (B.quotient ∘ q) v = B.core → G.degree v = 6)
    (odd : (NativeCoreParity.oddOutside B.map B.core).card ≤ 12)
    (remaining : NativeSimpleSaturatedFrontier.Residual B.map B.core) : False := by
  let canonical : G.LocallyFinite := fun v =>
    GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype (· ∈ G.neighborSet v)
  have equal : loc = canonical := funext fun _ => Subsingleton.elim _ _
  subst loc
  exact no_residual rotation geometry d degree₀ profile even F outer sphere B marked
    degrees flat odd remaining

end
end Presentation
end FourColor.OriginalWheelFlatBoundary
