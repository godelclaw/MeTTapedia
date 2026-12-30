import MettapediaFourColor.LocalPortTrinitySupply
import MettapediaFourColor.StraightOppositeMass

/-!
# Detecting and repairing incompatible opening counts on the spherical dual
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

theorem trinity_cuts : Trinity.Disks R := by
  intro x y h b t f
  exact planar_disk D sph uniq g (I := Trinity.patch x y h b) (h := x)
    (.inl (.inl rfl)) (f.core.a.spoke 0) f.star (f.distinct geo) (by decide)
    (f.outside geo) f.sectors f.account

variable {r : V → F2} {U : Finset V} (state : Narrow G r U)
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include state

/-- The extra constraint on the same weights that enter the opposite-side law. -/
theorem trinity_loads (fail : ¬∃ q, Better G r q) : Trinity.Proportions R (mass H) :=
  Trinity.locked (basic_atlas D sph uniq g geo) (trinity_cuts D sph uniq g geo)
    (fun _ ok => fail (from_colour D sph g state ok))

include all

theorem trinity_gain {S : Face D → Prop} {e : (H).Dart} {n m : ℕ}
    (chain : Trinity.Compare R S e e n m) (less : m < n) :
    ∃ q, Better G r q := by
  obtain ⟨_,start⟩ := open_edge D sph g e.adj all
  obtain ⟨_,_,good⟩ := chain.repair less (basic_atlas D sph uniq g geo)
    (trinity_cuts D sph uniq g geo) (opposite_cuts D sph uniq g) start
  exact from_colour D sph g state good

theorem trinity_contact {h j w x z u v t : Face D} (c : Trinity.Contact H h j w x z u v t) :
    ∃ q, Better G r q :=
  trinity_gain D sph uniq g geo state all (c.loop geo) (by decide)

end
end Sphere
end FourColor.Augment.Local.Straight
