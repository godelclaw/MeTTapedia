import MettapediaFourColor.NativeSourceNormalization

/-!
# Lift a reconstructed spherical submap reduction to its actual source

The vertex and dart injections preserve original endpoints and edge
reversal. Complete colouring reconstruction preserves every retained
vertex value. Euler's formula identifies the six-dart loss per removed
vertex; the step count records this geometric loss, including cap cuts.
-/
namespace FourColor.NativeSubmapReductionLift
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E W F : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (R : RotationSystem.{0, 0, 0} V E) (S : RotationSystem.{0, 0, 0} W F)

theorem spherical_darts (geometry : Geometry R) :
    Fintype.card R.D + 12 = 6 * Fintype.card V := by
  have faces := EulerianSphere.dart_count R geometry
  have edges := R.card_darts_eq_twice_card_edges
  have balance := geometry.euler
  omega

variable (geometry : Geometry R) (vertex : W → V) (vertexInjective : Function.Injective vertex)
  (projection : S.D → R.D) (injective : Function.Injective projection)
  (edge : ∀ d, projection (S.alpha d) = R.alpha (projection d))
  (source : ∀ d, vertex (S.vertOf d) = R.vertOf (projection d))
  (restore : ∀ colour : (rotationPrimalGraph S).Coloring (Fin 4),
    ∃ full : (rotationPrimalGraph R).Coloring (Fin 4), ∀ v, full (vertex v) = colour v)
  (B : NativeTwoNormalization.Form S)

def lift : NativeTwoNormalization.Form R where
  Vertex := B.Vertex
  Edge := B.Edge
  map := B.map
  core := B.core
  geometry := B.geometry
  minimum := B.minimum
  upper := B.upper
  remote := B.remote
  odd := B.odd
  low := B.low
  vertexMap v := vertex (B.vertexMap v)
  vertexInjective := vertexInjective.comp B.vertexInjective
  projection d := projection (B.projection d)
  injective := injective.comp B.injective
  edge_preserved := fun d => (congrArg projection (B.edge_preserved d)).trans (edge _)
  source_preserved := fun d => (congrArg vertex (B.source_preserved d)).trans (source _)
  steps := Fintype.card V - Fintype.card B.Vertex
  dart_count := by
    have old := spherical_darts R geometry
    have child := spherical_darts B.map B.geometry
    have bound := Fintype.card_le_of_injective _ (vertexInjective.comp B.vertexInjective)
    omega
  reconstruct := by
    intro colour
    obtain ⟨middle, kept⟩ := B.reconstruct colour
    obtain ⟨full, original⟩ := restore middle
    exact ⟨full, fun v => (original (B.vertexMap v)).trans (kept v)⟩

theorem positive (strict : Nat.card B.map.D < Nat.card R.D) :
    0 < (lift R S geometry vertex vertexInjective projection injective edge source
      restore B).steps := by
  have count := (lift R S geometry vertex vertexInjective projection injective edge source
    restore B).dart_count
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at strict
  change Fintype.card B.map.D + 6 *
    (lift R S geometry vertex vertexInjective projection injective edge source restore B).steps =
      Fintype.card R.D at count
  omega


/-- Preserve the exact graph image as well as actual retained darts. -/
def source_lift (quotient : V → W) (fixed : ∀ v, quotient (vertex v) = v)
    (observed : (rotationPrimalGraph R).map quotient = rotationPrimalGraph S)
    (core : W) (single : SourceConnectedFibres.SingleCore quotient core)
    (fibres : SourceConnectedFibres.Connected (rotationPrimalGraph R) quotient)
    (next : NativeSourceNormalization.Form S)
    (marked : next.quotient core = next.core) : NativeSourceNormalization.Form R where
  toNative := lift R S geometry vertex vertexInjective projection injective edge source
    restore next.toNative
  quotient := next.quotient ∘ quotient
  retained := by
    intro v
    change next.quotient (quotient (vertex (next.vertexMap v))) = v
    rw [fixed,next.retained]
  graph_image := by
    change (rotationPrimalGraph R).map (next.quotient ∘ quotient) =
      rotationPrimalGraph next.map
    rw [← SimpleGraph.map_map,observed,next.graph_image]
  connected_fibres := by
    apply SourceConnectedFibres.comp (rotationPrimalGraph R) quotient fibres next.quotient
    rw [observed]
    exact next.connected_fibres
  single_core := SourceConnectedFibres.single_comp quotient core single next.quotient next.core
    next.single_core marked

end
end FourColor.NativeSubmapReductionLift
