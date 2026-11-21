import MettapediaFourColor.SourceQuotientCounts
import MettapediaFourColor.SourceRegionDensity
import MettapediaFourColor.NativeSourceConnectedShore
import MettapediaFourColor.NativeSimpleSaturatedFrontier

/-!
# The absorbed original pentagons account for native core degree

An exact simple spherical quotient with one nonsingleton fibre satisfies
`internal_edges + core_degree + absorbed_fives = 3 region_vertices + 3`.
This follows from the two actual Euler identities, exterior edge
preservation and original degree incidence. In combination with source
density it constrains saturated native continuations without assuming
their source reachability or a successful reduction.
-/
namespace FourColor.SourceCollapsedRegionAccount

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24RotationCutDartDecomposition EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V : Type} [Fintype X] [DecidableEq X]
  {G : SimpleGraph X} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)

def pentagons (q : X → V) (core : V) : Finset X :=
  Finset.univ.filter (fun v => q v = core ∧ G.degree v = 5)

include sphere in
theorem sphere_edges : Nat.card G.edgeSet + 6 = 3*Nat.card X := by
  have faces := SourceRegionEuler.total_faces rotation sphere
  have euler := sphere.euler
  simp only [Nat.card_eq_fintype_card] at faces ⊢
  omega

theorem core_degrees (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (q : X → V) (core : V) :
    Nat.card (RetainedDart rotation.toRotationSystem (fun v => q v = core)) +
      (pentagons (G := G) q core).card = 6*Nat.card {v // q v = core} := by
  let K := Finset.univ.filter (fun v => q v = core)
  have terms (v : X) : G.degree v + (if G.degree v = 5 then 1 else 0) = 6 := by
    rcases degrees v with five | six
    · simp [five]
    · simp [six]
  have sum := Finset.sum_congr (s₁ := K) rfl (fun v _ => terms v)
  rw [Finset.sum_add_distrib] at sum
  have fiveCount : (∑ v ∈ K, if G.degree v = 5 then 1 else 0) =
      (pentagons (G := G) q core).card := by
    simp [K,pentagons,Finset.filter_filter]
  rw [fiveCount] at sum
  simp only [Finset.sum_const,smul_eq_mul] at sum
  have incidence := GraphShoreIncidenceCount.retained_degree_sum
    rotation.toRotationSystem (fun v => q v = core)
  have at_vertex (v : X) : (rotation.toRotationSystem.dartsAt v).card = G.degree v :=
    EulerianSimpleColouring.degree G rotation v
  simp_rw [at_vertex] at incidence
  have Kcard : K.card = Nat.card {v // q v = core} := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,K]
  rw [← Nat.card_eq_fintype_card] at incidence
  change Nat.card (RetainedDart rotation.toRotationSystem (fun v => q v = core)) =
    ∑ v ∈ K, G.degree v at incidence
  omega

variable {E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (simple : NativeSimpleCore.Simple R) (q : X → V)
  (onto : Function.Surjective q)
  (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)

include sphere geometry simple onto observed single in
theorem account (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    Nat.card (G.induce {v | q v = core}).edgeSet + degree R core +
      (pentagons (G := G) q core).card = 3*Nat.card {v // q v = core} + 3 := by
  have original := sphere_edges rotation sphere
  have native := sphere_edges (NativeSimpleRealization.data R simple)
    (NativeSimpleRealization.sphere R simple geometry)
  have vertexCount := SourceQuotientCounts.vertices q core onto single
  have outside := SourceQuotientCounts.exterior_edges G q core onto single
  rw [observed] at outside
  have puncture := SourceQuotientCounts.puncture_edges (rotationPrimalGraph R) core
  have coreDegree : (rotationPrimalGraph R).degree core = degree R core :=
    (SimpleGraph.degree_instance_independent core _ _).trans
      (NativeSimpleRealization.degree R simple core)
  rw [coreDegree] at puncture
  have incidences := SourceQuotientCounts.region_degrees G rotation {v | q v = core}
  change Nat.card (G.induce {v | q v = core}).edgeSet + Nat.card G.edgeSet =
    Nat.card (G.induce {v | q v ≠ core}).edgeSet +
      Nat.card (RetainedDart rotation.toRotationSystem (fun v => q v = core)) at incidences
  have degreesCount := core_degrees rotation degrees q core
  omega

include sphere geometry simple onto observed single in
theorem colourable_or_resource (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (fibres : SourceConnectedFibres.Connected G q)
    (large : 7 ≤ Nat.card {v // q v = core})
    (opposite : 7 ≤ Nat.card {v // q v ≠ core}) :
    G.Colorable 4 ∨ 12 ≤ degree R core + (pentagons (G := G) q core).card := by
  have shores := NativeSourceConnectedShore.both R geometry G q observed onto fibres core
  rcases SourceRegionDensity.colourable_or_bound rotation sphere degrees
      (fun v => q v = core) shores.1 shores.2 large opposite with solved | density
  · exact Or.inl solved
  · have exactCount := account rotation sphere R core geometry simple q onto observed single degrees
    exact Or.inr (by omega)

include sphere geometry onto observed single in
theorem saturated (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (fibres : SourceConnectedFibres.Connected G q)
    (large : 7 ≤ Nat.card {v // q v = core})
    (opposite : 7 ≤ Nat.card {v // q v ≠ core})
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (remaining : NativeSimpleSaturatedFrontier.Residual R core) :
    G.Colorable 4 ∨ 6 ≤ 2*(NativeThreeFringeSupply.threes R core).card +
      (pentagons (G := G) q core).card := by
  rcases colourable_or_resource rotation sphere R core geometry remaining.simple
      q onto observed single degrees fibres large opposite with solved | bound
  · exact Or.inl solved
  · have cases := NativeSimpleSaturatedFrontier.remaining_cases R core geometry odd remaining
    exact Or.inr (by omega)

end
end FourColor.SourceCollapsedRegionAccount

#check FourColor.SourceCollapsedRegionAccount.account
#check FourColor.SourceCollapsedRegionAccount.saturated
