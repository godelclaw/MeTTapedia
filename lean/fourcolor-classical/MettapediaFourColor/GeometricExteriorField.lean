import MettapediaFourColor.TriangularDiskDoubleColouring
import MettapediaFourColor.InducedSphericalRotation
import MettapediaFourColor.BoundaryCornerSupply

/-!
# Exterior fields from actual induced disk geometry

The first-return rotation inherits spherical Euler balance and vertex
cycles from the original sphere. An exact simple exterior boundary and
retained interior stars then supply a complete three-colouring. This
removes the colouring input from the exterior corner-exchange consumer.

The disk hypotheses are explicit geometric obligations. They do not hold
for every connected deleted region: its complement may have cut vertices,
bridges or several components. Nor does the exterior field establish an
interior completion or a decreasing core reduction.
-/
namespace FourColor.GeometricExteriorField

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : Data G) (s : Finset V)
  (outer : (G.induce (s : Set V)).Dart)

abbrev exteriorRotation := InducedSphericalRotation.data G rotation s outer

/-- Only local geometry beyond the inherited spherical presentation is
required here. A crossing edge must meet the actual exterior boundary. -/
structure DiskExterior : Prop where
  connected : (G.induce (s : Set V)).Connected
  simple : Function.Injective (fun d :
    OuterDart (exteriorRotation G rotation s outer).toRotationSystem =>
    (exteriorRotation G rotation s outer).toRotationSystem.vertOf d.val)
  triangles : ∀ f : OrbitFace (exteriorRotation G rotation s outer).toRotationSystem,
    f ≠ TriangularDiskDouble.outer (exteriorRotation G rotation s outer).toRotationSystem →
    (orbitFaceDarts (exteriorRotation G rotation s outer).toRotationSystem f).card = 3
  minimum : ∀ v, 2 ≤ (G.induce (s : Set V)).degree v
  frontier : ∀ v : ↥s, (∃ w, w ∉ s ∧ G.Adj v.val w) →
    boundary (exteriorRotation G rotation s outer).toRotationSystem v

theorem three_colourable (sphere : SphericalSixStarSupply.Sphere G rotation)
    (disk : DiskExterior G rotation s outer)
    (even : ∀ v ∈ s, Even (G.degree v)) :
    (G.induce (s : Set V)).Colorable 3 := by
  let R := (exteriorRotation G rotation s outer).toRotationSystem
  have geometry : DiskGeometry R := {
    connected := by
      change (rotationPrimalGraph (exteriorRotation G rotation s outer).toRotationSystem).Connected
      rw [EulerianSimpleColouring.primal]
      exact disk.connected
    cyclic := InducedSphericalRotation.cyclic G rotation s sphere outer
    euler := InducedSphericalRotation.euler G rotation s sphere outer disk.connected
    outer_simple := disk.simple
    triangles := disk.triangles
    minimum := fun v => by
      change 2 ≤ degree (exteriorRotation G rotation s outer).toRotationSystem v
      rw [EulerianSimpleColouring.degree]
      exact disk.minimum v }
  have parity : ∀ v, ¬ boundary R v → Even (degree R v) := by
    intro v interior
    have complete : G.neighborSet v.val ⊆ (s : Set V) := by
      intro w edge
      by_contra absent
      exact interior (disk.frontier v ⟨w,absent,edge⟩)
    change Even (degree (exteriorRotation G rotation s outer).toRotationSystem v)
    rw [EulerianSimpleColouring.degree]
    have equality := G.degree_induce_of_neighborSet_subset complete
    have same : (G.induce (s : Set V)).degree v = G.degree v.val :=
      ((G.induce (s : Set V)).degree_instance_independent v _ _).trans
        (equality.trans (G.degree_instance_independent v.val _ _))
    rw [same]
    exact even v.val v.property
  have result := TriangularDiskDouble.three_colourable R geometry parity
  change (rotationPrimalGraph (exteriorRotation G rotation s outer).toRotationSystem).Colorable 3
    at result
  simpa only [EulerianSimpleColouring.primal] using result

/-- One field is extended to ambient labels; values on deleted vertices
are immaterial. All actual edges in the exterior remain proper. -/
theorem ambient_field (sphere : SphericalSixStarSupply.Sphere G rotation)
    (disk : DiskExterior G rotation s outer)
    (even : ∀ v ∈ s, Even (G.degree v)) :
    ∃ c : V → Fin 3, ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y := by
  obtain ⟨C⟩ := three_colourable G rotation s outer sphere disk even
  let c (v : V) : Fin 3 := if h : v ∈ s then C ⟨v,h⟩ else 0
  refine ⟨c,?_⟩
  intro x hx y hy edge
  simpa only [c,dite_eq_left hx,dite_eq_left hy] using
    C.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) edge

end
end FourColor.GeometricExteriorField
