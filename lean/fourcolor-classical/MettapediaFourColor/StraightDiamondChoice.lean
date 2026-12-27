import MettapediaFourColor.StraightDiamondShelter
import MettapediaFourColor.LocalPortDiamondWall
import MettapediaFourColor.LocalPortFloodClusterCover
import MettapediaFourColor.LocalPortFloodDivide

/-!
# A geometric dichotomy in the residual gain domain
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

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)


open Diamond

variable {x : Face D} {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) (state : Narrow G r U)

include g geo all state in
theorem wall_or_gain (c : Coupled H x) (supply : Crossings H) :
    (∃ q, Better G r q) ∨ ∃ y, Coupled H y ∧ Wall H y := by
  by_cases a : ∃ q, Better G r q
  · exact .inl a
  obtain ⟨z,k,_,e⟩ := every_patch D sph uniq g geo all state a c
  exact .inr (e.wall geo k supply)

variable (six : CubicDualInternallySixConnected G)
include g six all

/-- Only geometric hypotheses besides the original residual data.
In particular, no comparison, order, class or opening is supplied. -/
theorem patch_selection (initial : Residual G (FourColor.Augment.Local.around D) r U)
    (c : Coupled H x) (supply : Crossings H)
    (safe : ∀ y, Coupled H y → ¬Wall H y) : ∃ q, Better G r q := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  rcases wall_or_gain D sph shared g ok all initial.narrow c supply with gain|⟨y,e,w⟩
  · exact gain
  exact (safe y e w).elim

/-- Large vertices with a common neighbour can be adjacent.
Only distance exactly two is excluded here. -/
theorem near_or_far (initial : Residual G (FourColor.Augment.Local.around D) r U)
    (c : Coupled H x) (supply : Crossings H)
    (dist : ∀ a b v, 7 ≤ (H).degree a → 7 ≤ (H).degree b → a ≠ b →
      (H).Adj v a → (H).Adj v b → (H).Adj a b) : ∃ q, Better G r q := by
  apply patch_selection D sph g all six initial c supply
  rintro y _ ⟨a,b,_,ne,na,da,db,l,m,_⟩
  exact na (dist _ _ _ da db ne l m)

/-- The pentagon restriction and the previous distance bound apply
on the same graph with no additional induction hypothesis. -/
theorem patch_obstruction (initial : Residual G (FourColor.Augment.Local.around D) r U)
    (no : ¬∃ q, Better G r q) :
    ClusterCover H ∧ ∀ x, Coupled H x →
      ∃ z, Coupled H z ∧ Reach H (Low H) x z ∧
        Diamond.Sheltered (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) z := by
  refine ⟨cluster_cover D sph g six (wheel_fields D sph g all) ?_,?_⟩
  · exact fun col => no (gain_of_tait g initial.narrow col)
  intro x c
  let shared := unique_edges D sph g six.1
  exact every_patch D sph shared g (geometry D sph shared g six) all initial.narrow no c

end
end Sphere
end FourColor.Augment.Local.Straight
