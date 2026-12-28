import MettapediaFourColor.StraightOppositeGain
import MettapediaFourColor.StraightPolePersistRemaining
import MettapediaFourColor.StraightPoleNineLargeGain

/-!
# One simultaneous system of opening counts

A failed improvement gives positive integer edge weights on the
entire dual. A comparison may use any patch, with the same weights
on overlaps. Their definition counts all labelled colourings with
just the specified conflict. The stronger single-class statements
are used separately for reconstruction.
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

structure Loads {W : Type} {K : SimpleGraph W} [K.LocallyFinite] (R : Data K)
    (X : W → W → ℤ) : Prop where
  pos : ∀ ⦃i j⦄, K.Adj i j → 0 < X i j
  sym : ∀ i j, X i j = X j i
  five : ∀ ⦃h x y⦄, K.degree h = 5 → K.Adj h x → K.Adj h y → X h x = X h y
  six : ∀ ⦃h⦄ ⦃r : Fin 6 → W⦄, RimAt R h r →
    X h (r 0) + X h (r 1) = X h (r 3) + X h (r 4)
  pair : ∀ ⦃h⦄ ⦃r : Fin 6 → W⦄, RimAt R h r → K.degree (r 0) = 5 →
    K.degree (r 1) = 5 → X h (r 5) + X h (r 2) = 3 * X h (r 0)
  seven : ∀ ⦃h J Y⦄, Triple.Rows R h J Y → RimAt R h (Opposite.spokes J) →
    X h (J 4) = X h (J 5) ∧ 9 * X h (J 1) ≤ 4 * X h (J 4)
  step : ∀ ⦃S⦄ ⦃e a : K.Dart⦄, Opposite.Step R S e a → 5 * X e.fst e.snd ≤ 4 * X a.fst a.snd

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))
local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)

include g geo in
theorem opening_loads (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) (fail : ¬∃ q, Better G r q) :
    Loads R (mass H) := by
  let P : (Face D → Ink) → Prop := fun _ => True
  have blocked (S : Face D → Prop) : Triple.Blocked R S P :=
    ⟨basic_atlas D sph uniq g geo,.all _,fun _ _ ok => fail (from_colour D sph g state ok)⟩
  have f := blocked (fun _ => True)
  have cut := opposite_cuts D sph uniq g
  constructor
  · intro i j e
    obtain ⟨_,op⟩ := open_edge D sph g e all
    exact positive op
  · exact Moment.symmetry H
  · intro h x y deg l m
    simpa only [P,count_all] using f.pentagon trivial deg l m
  · intro h r c
    simpa only [P,count_all] using f.balance trivial c
  · intro h r c l m
    simpa only [P,count_all] using f.flanks trivial c trivial trivial l m
  · intro h J Y b rim
    have d : Triple.Turn R (fun _ => True) h J Y :=
      ⟨b,rim,at_hub D sph uniq g rim (by decide),trivial,fun _ _ => trivial⟩
    have pair := Opposite.ports b (P := P) (.all _) rim (cut b rim) f.no
    have bound := Opposite.split cut d f 4 (.inl rfl)
    simpa only [P,count_all] using And.intro pair bound
  · intro S e a link
    simpa only [P,Triple.rate,count_all] using link.grow cut (blocked S)

/-- The input beyond persistence is purely geometric and arithmetic.
The edge weights can be treated as arbitrary positive integers obeying
the displayed equations, or the actual counts can be used. -/
theorem persist_of_loads
    (solve : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
      (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
      (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
      ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
      LockedMarks D sph → LockedTriples D sph → Persistent D sph →
      10 ≤ (LargeFaces (dual D sph)).card →
      Loads (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) (mass (dual D sph)) →
      ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q) :
    PersistRemaining := by
  intro V _ _ G _ D sph six size g all supply one three joint r U state
  by_contra fail
  have no : ¬TaitColorable G := fun t => fail (gain_of_tait g state.narrow t)
  let uniq := unique_edges D sph g six.1
  exact fail (solve G D sph six size g all supply one three joint
    (lower_ten D sph g six (erase_single D sph g all) no)
    (opening_loads D sph uniq g (geometry D sph uniq g six) all state.narrow fail)
    r U state)

end
end Sphere
end FourColor.Augment.Local.Straight
