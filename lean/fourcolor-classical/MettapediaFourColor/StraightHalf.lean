import MettapediaFourColor.LocalPortHalfWeights
import MettapediaFourColor.StraightSlope
import MettapediaFourColor.StraightTrinity
import MettapediaFourColor.StraightIsolatedResidual

/-!
# Returns and terminal contacts in the spherical dual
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

include g geo


open Surround

/-- All exits of the far hexagon in each patch describe one
and the same family of positive edge weights. -/
structure ContactFrontier {W : Type} {K : SimpleGraph W} [K.LocallyFinite] [Fintype W]
    (Krot : Data K) (X : W → W → ℤ) : Prop where
  basic : Loads Krot X
  triangles : Trinity.Proportions Krot X
  second : ∀ ⦃x y h b r s⦄, Slope.Rows Krot x y h b r s → Slope.Profile X y h b r s
  acyclic : ∀ S, ¬Slope.Circuit Krot S
  ends : ∀ a ∈ Toll.involved K, ∃ i ∈ Toll.involved K, Slope.Reach Krot (fun _ => True) a i ∧
    Slope.Terminal Krot (fun _ => True) (Toll.involved K) i

theorem half_repair {S : Face D → Prop} (loop : Slope.Circuit R S) :
    ∃ h l, (H).Adj h l ∧ S h ∧ ∀ p, Defect H h l p →
      ∃ q, Vertex.Route (erase H S) p q ∧ Vertex.Proper H q :=
  loop.repair (slope_cuts D sph uniq g geo) (basic_atlas D sph uniq g geo)

variable {r : V → F2} {U : Finset V} (state : Narrow G r U)
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include state all

theorem half_gain {S : Face D → Prop} (loop : Slope.Circuit R S) : ∃ q, Better G r q := by
  obtain ⟨_, _, e, _, fix⟩ := half_repair D sph uniq g geo loop
  obtain ⟨_, start⟩ := open_edge D sph g e all
  obtain ⟨_, _, good⟩ := fix _ start
  exact from_colour D sph g state good

theorem charge_gain {S : Face D → Prop} {e a i : (H).Dart} (step : Slope.Charge R S e a i)
    (back : Slope.Pass R S a e) : ∃ q, Better G r q := by
  obtain ⟨_, start⟩ := open_edge D sph g i.adj all
  obtain ⟨_, _, good⟩ := step.repair back (slope_cuts D sph uniq g geo)
    (basic_atlas D sph uniq g geo) start
  exact from_colour D sph g state good

theorem half_ratio_gain {S : Face D → Prop} {e : (H).Dart} {n m : ℕ}
    (chain : Slope.Ratio R S e e n m) (less : m < n) :
    ∃ q, Better G r q := by
  obtain ⟨_, start⟩ := open_edge D sph g e.adj all
  obtain ⟨_, _, good⟩ := chain.repair less (basic_atlas D sph uniq g geo)
    (slope_cuts D sph uniq g geo) (trinity_cuts D sph uniq g geo)
    (opposite_cuts D sph uniq g) start
  exact from_colour D sph g state good

theorem frontier (fail : ¬∃ q, Better G r q) : ContactFrontier R (mass H) := by
  have blocked : Triple.Blocked R (fun _ => True) (fun _ => True) :=
    ⟨basic_atlas D sph uniq g geo, .all _, fun _ _ ok => fail (from_colour D sph g state ok)⟩
  have none (S) : ¬Slope.Circuit R S := fun t => fail (half_gain D sph uniq g geo state all t)
  refine ⟨opening_loads D sph uniq g geo all state fail,
    trinity_loads D sph uniq g geo state fail, ?_, none, ?_⟩
  · intro x y h b m n f
    have q := Slope.profile (slope_cuts D sph uniq g geo) blocked f trivial trivial trivial trivial
    simpa only [show Moment.count (fun _ => True) H = mass H from
      funext fun a => funext fun c => count_all _ a c] using q
  exact fun _ ha => (Slope.terminal_or_return R _ _ ha).resolve_right (none _)

end
end Sphere
end FourColor.Augment.Local.Straight
