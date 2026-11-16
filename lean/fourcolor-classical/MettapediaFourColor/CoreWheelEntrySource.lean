import MettapediaFourColor.CoreWheelEntry
import MettapediaFourColor.OriginalWheelSupply
import MettapediaFourColor.NativeFiveSixColouringAlternative

/-!
# Original five/six geometry supplies an initial low quotient fringe

Euler supplies an all-six star; the native recognizer supplies its entire
wheel occurrence. Its exact simple quotient has a core neighbour of degree
at most four, noncore degree at most six and the original remote-five budget.
The retained-dart carrier is planar and strictly smaller, and every complete
quotient colouring reconstructs the source. Its digons are still retained:
no native triangular normalization or closed colouring induction is claimed.
-/
namespace FourColor.CoreWheelEntrySource

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local instance (P : MatchedWheelOccurrence.Data G) : Fintype (CoreWheelRemote.Vertex P) :=
  Fintype.ofFinite _
local instance (P : MatchedWheelOccurrence.Data G) : DecidableEq (CoreWheelRemote.Vertex P) :=
  Classical.decEq _
local instance (P : MatchedWheelOccurrence.Data G) : DecidableRel (CoreWheelRemote.graph P).Adj :=
  fun _ _ => Classical.propDecidable _

def Entry (tri : ExceptionalOverlap.Triangular rotation) (P : MatchedWheelOccurrence.Data G) : Prop :=
  G.degree P.hub = 6 ∧
  (∀ w, w ≠ CoreWheelRemote.quotient P P.hub → (CoreWheelRemote.graph P).degree w ≤ 6) ∧
  (∀ w, w ≠ CoreWheelRemote.quotient P P.hub →
    ¬ (CoreWheelRemote.graph P).Adj (CoreWheelRemote.quotient P P.hub) w →
      5 ≤ (CoreWheelRemote.graph P).degree w) ∧
  (CoreFringeCurvature.remoteFive (CoreWheelRemote.graph P)
    (CoreWheelRemote.quotient P P.hub)).card ≤ 12 ∧
  (∃ w, (CoreWheelRemote.graph P).Adj (CoreWheelRemote.quotient P P.hub) w ∧
    (CoreWheelRemote.graph P).degree w ≤ 4) ∧
  (QuotientDartGeometry.carrier rotation tri (CoreWheelRemote.quotient P)).Planar ∧
  Nat.card {d : G.Dart // QuotientDartGeometry.keep (CoreWheelRemote.quotient P) d} <
    Nat.card G.Dart ∧
  (∀ C : (CoreWheelRemote.graph P).Coloring Color, ∃ full : G.Coloring Color,
    ∀ x, (∀ j, x ≠ P.petal j) → full x = C (CoreWheelRemote.quotient P x))

include sphere degrees in
theorem supplied
    (filling : ∀ cycle : cycleGraph 5 ↪g G,
      ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (cycle i))
    (large : 72 < Fintype.card V) :
    ∃ P : MatchedWheelOccurrence.Data G,
      Entry rotation (OriginalWheelSupply.geometry rotation sphere degrees filling).triangular P := by
  obtain ⟨hub,six,neighbours⟩ := SphericalSixStarSupply.supply_of_twelve G degrees
    (SphericalSixStarSupply.defects_twelve G rotation sphere degrees) large
  obtain ⟨v,edge⟩ := (G.degree_pos_iff_exists_adj hub).mp (by omega)
  let d : G.Dart := ⟨(hub,v),edge⟩
  have degree : G.degree d.fst = 1 + 5 := six
  have profile (i : EvenWheelBoundaryReading.Index 1) :
      G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6 :=
    neighbours _ (EvenWheelBoundaryReading.petal_adjacent rotation d i)
  let geometry := OriginalWheelSupply.geometry rotation sphere degrees filling
  let even : Even (1 + 5) := by decide
  let P := CoreWheelEntry.occurrence rotation geometry d degree profile even
  have remote := CoreWheelRemote.original_sphere P rotation sphere degrees
  have apart : JointWheelExterior.NoCross (CoreWheelRemote.family P) := by
    intro i j different
    exact (different (Subsingleton.elim i j)).elim
  have boundaries : ∀ i : Unit,
      (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) i)).Connected := by
    intro i
    exact GeometricWheelOpenBoundary.occurrence_boundary rotation geometry d degree ∅
      (CoreWheelEntry.empty_profile rotation d profile) even (by simp)
  have planar := (JointWheelCarrierPlanar.planar_and_faithful rotation geometry.triangular sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) apart boundaries).1
  refine ⟨P,degree,CoreQuotientUpperDegree.wheel P degrees,remote.1,remote.2,
    CoreWheelEntry.supplied_low rotation geometry d degree profile even ?_,planar,
    JointWheelQuotient.strict_darts (CoreWheelRemote.family P) (CoreWheelRemote.separated P) (),?_⟩
  · intro x
    rcases degrees x with five | six <;> omega
  · intro C
    refine ⟨JointWheelReconstruction.reconstruct (CoreWheelRemote.family P)
      (CoreWheelRemote.separated P) C,?_⟩
    intro x not_petal
    exact JointWheelReconstruction.reconstruct_unchanged (CoreWheelRemote.family P)
      (CoreWheelRemote.separated P) C x (fun _ j => not_petal j)

include sphere degrees in
theorem original_alternative (large : 72 < Fintype.card V) : G.Colorable 4 ∨
    ∃ tri : ExceptionalOverlap.Triangular rotation, ∃ P : MatchedWheelOccurrence.Data G,
      Entry rotation tri P := by
  rcases NativeFiveSixColouringAlternative.colourable_or_filled rotation sphere degrees with
    solved | filled
  · exact Or.inl solved
  · obtain ⟨P,entry⟩ := supplied rotation sphere degrees filled large
    exact Or.inr ⟨(OriginalWheelSupply.geometry rotation sphere degrees filled).triangular,P,entry⟩

end
end FourColor.CoreWheelEntrySource
