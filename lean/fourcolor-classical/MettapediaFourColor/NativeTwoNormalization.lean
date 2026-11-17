import MettapediaFourColor.NativeTwoContinuation

/-!
# Terminating native two-star normalization with shared colourings

Every selected deletion has six-dart descent. The marker may move when it
is deleted. The actual output keeps the native curvature frame, low fringe
and total odd budget and has minimum degree three. Small outputs are
independently coloured. All surviving vertex colours and edge occurrences
are transported back through the complete deletion chain.
-/
namespace FourColor.NativeTwoNormalization

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianTwoStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

universe u v w

structure Form {V : Type u} {E : Type v}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (R : RotationSystem.{u, v, w} V E) where
  Vertex : Type u
  Edge : Type v
  [vertices : Fintype Vertex]
  [vertexEq : DecidableEq Vertex]
  [edges : Fintype Edge]
  [edgeEq : DecidableEq Edge]
  map : RotationSystem.{u, v, w} Vertex Edge
  core : Vertex
  geometry : Geometry map
  minimum : ∀ x, 3 ≤ degree map x
  upper : ∀ x, x ≠ core → degree map x ≤ 6
  remote : ∀ x, x ≠ core → ¬ (rotationPrimalGraph map).Adj core x → 5 ≤ degree map x
  odd : (NativeCoreParity.oddOutside map core).card ≤ 12
  low : ∃ x, (rotationPrimalGraph map).Adj core x ∧ degree map x ≤ 4
  vertexMap : Vertex → V
  vertexInjective : Function.Injective vertexMap
  projection : map.D → R.D
  injective : Function.Injective projection
  edge_preserved : ∀ d, projection (map.alpha d) = R.alpha (projection d)
  source_preserved : ∀ d, vertexMap (map.vertOf d) = R.vertOf (projection d)
  steps : ℕ
  dart_count : Fintype.card map.D + 6 * steps = Fintype.card R.D
  reconstruct : ∀ colour : (rotationPrimalGraph map).Coloring (Fin 4),
    ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
      ∀ x, full (vertexMap x) = colour x

attribute [instance] Form.vertices Form.vertexEq Form.edges Form.edgeEq

variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{u, v, w} V E)

theorem size_le (F : Form R) : Fintype.card F.map.D ≤ Fintype.card R.D := by
  have count := F.dart_count
  omega

theorem strict_of_steps (F : Form R) (positive : 0 < F.steps) :
    Fintype.card F.map.D < Fintype.card R.D := by
  have count := F.dart_count
  omega

def identity (core : V) (geometry : Geometry R)
    (minimum : ∀ x, 3 ≤ degree R x)
    (upper : ∀ x, x ≠ core → degree R x ≤ 6)
    (remote : ∀ x, x ≠ core → ¬ (rotationPrimalGraph R).Adj core x → 5 ≤ degree R x)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ x, (rotationPrimalGraph R).Adj core x ∧ degree R x ≤ 4) : Form R where
  Vertex := V
  Edge := E
  map := R
  core := core
  geometry := geometry
  minimum := minimum
  upper := upper
  remote := remote
  odd := odd
  low := low
  vertexMap := id
  vertexInjective := Function.injective_id
  projection := id
  injective := Function.injective_id
  edge_preserved := fun _ => rfl
  source_preserved := fun _ => rfl
  steps := 0
  dart_count := by simp
  reconstruct := fun colour => ⟨colour,fun _ => rfl⟩

def prepend (d : R.D) (geometry : Geometry R) (two : degree R (R.vertOf d) = 2)
    (nonbase : 3 < Fintype.card V)
    (next : Form (EulerianTwoStar.reduced R d geometry two nonbase)) : Form R where
  Vertex := next.Vertex
  Edge := next.Edge
  map := next.map
  core := next.core
  geometry := next.geometry
  minimum := next.minimum
  upper := next.upper
  remote := next.remote
  odd := next.odd
  low := next.low
  vertexMap := fun x => (next.vertexMap x).val
  vertexInjective := Subtype.val_injective.comp next.vertexInjective
  projection := fun x => (next.projection x).val
  injective := Subtype.val_injective.comp next.injective
  edge_preserved := fun x => congrArg Subtype.val (next.edge_preserved x)
  source_preserved := fun x => congrArg Subtype.val (next.source_preserved x)
  steps := next.steps + 1
  dart_count := by
    have first := EulerianTwoStar.dart_count_reduced R d geometry two nonbase
    have rest := next.dart_count
    omega
  reconstruct := by
    intro colour
    obtain ⟨middle,restoreRest⟩ := next.reconstruct colour
    obtain ⟨full,restoreFirst⟩ := NativeCoreTwoStar.reconstruct R d geometry two nonbase middle
    exact ⟨full,fun x => (restoreFirst (next.vertexMap x)).trans (restoreRest x)⟩

theorem normalize (core : V) (geometry : Geometry R)
    (upper : ∀ x, x ≠ core → degree R x ≤ 6)
    (remote : ∀ x, x ≠ core → ¬ (rotationPrimalGraph R).Adj core x → 5 ≤ degree R x)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ x, (rotationPrimalGraph R).Adj core x ∧ degree R x ≤ 4) :
    (rotationPrimalGraph R).Colorable 4 ∨ Nonempty (Form R) := by
  generalize size : Fintype.card R.D = n
  induction n using Nat.strong_induction_on generalizing V E with
  | h n ih =>
    by_cases small : Fintype.card V ≤ 4
    · exact Or.inl (SimpleGraph.Colorable.mono small
        (rotationPrimalGraph R).colorable_of_fintype)
    · by_cases minimum : ∀ x, 3 ≤ degree R x
      · exact Or.inr ⟨identity R core geometry minimum upper remote odd low⟩
      · obtain ⟨d,two,upper',remote',odd'⟩ :=
          NativeTwoContinuation.selected R core geometry upper remote odd minimum
        have nonbase : 3 < Fintype.card V := by omega
        let S := EulerianTwoStar.reduced R d geometry two nonbase
        let C := projectVertex R d geometry two nonbase (R.vertOf (R.alpha d))
        have sphere := sphere_reduced R d geometry two nonbase
        have higher := NativeCoreTwoUpper.upper R d geometry two nonbase upper'
        have lower := NativeCoreTwoStar.remote_minimum R d geometry two nonbase remote'
        have budget := (NativeCoreParity.two_budget R d geometry two nonbase).trans odd'
        have nextLow := NativeCoreTwoUpper.supplied_low R d geometry two nonbase upper'
        have smaller : Fintype.card S.D < n := by
          have count := dart_count_reduced R d geometry two nonbase
          change Fintype.card S.D + 6 = Fintype.card R.D at count
          omega
        rcases ih (Fintype.card S.D) smaller S C sphere higher lower budget nextLow rfl with
          solved | normalized
        · obtain ⟨full,_⟩ := NativeCoreTwoStar.reconstruct R d geometry two nonbase solved.some
          exact Or.inl ⟨full⟩
        · obtain ⟨next⟩ := normalized
          exact Or.inr ⟨prepend R d geometry two nonbase next⟩

end
end FourColor.NativeTwoNormalization
