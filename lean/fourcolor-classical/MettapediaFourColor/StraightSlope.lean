import MettapediaFourColor.LocalPortSlopeSupply
import MettapediaFourColor.StraightOppositeMass

/-!
# Strict increases at two adjacent hexagons in the spherical dual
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

theorem slope_cuts : Slope.Disks R := by
  intro x y h b r s f
  exact planar_disk D sph uniq g (I := Slope.patch x y h b) (h := y)
    (.inl (.inr (.inl rfl))) (f.core.b'.spoke 0) f.star (f.distinct geo) (by decide)
    (f.outside geo) f.sectors f.account

variable {x y h j u : Face D}

theorem slope_repair (run : Slope.Run R x y h j u) (last : (H).degree u = 5)
    {p : Face D → Ink} (start : Defect H h y p) :
    ∃ q, Vertex.Route (erase H (Slope.five x y h j u)) p q ∧ Vertex.Proper H q :=
  run.repair last (slope_cuts D sph uniq g geo) (basic_atlas D sph uniq g geo) start

variable {r : V → F2} {U : Finset V} (state : Narrow G r U)
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include state all

theorem slope_gain {S : Face D → Prop} {A : Finset (H).Dart} (net : Slope.Returns R S A)
    (nonempty : A.Nonempty) : ∃ q, Better G r q := by
  obtain ⟨e,he⟩ := nonempty
  obtain ⟨_,start⟩ := open_edge D sph g e.adj all
  obtain ⟨_,_,good⟩ := net.repair (slope_cuts D sph uniq g geo)
    (basic_atlas D sph uniq g geo) he start
  exact from_colour D sph g state good

theorem slope_run_gain (run : Slope.Run R x y h j u) (last : (H).degree u = 5) :
    ∃ q, Better G r q := by
  obtain ⟨_,start⟩ := open_edge D sph g run.hj.1.symm all
  obtain ⟨_,_,good⟩ := slope_repair D sph uniq g geo run last start
  exact from_colour D sph g state good

/-- Both exits are strictly heavier than the incoming pentagonal edge.
This uses availability of openings on all edges for the outer exit. -/
theorem slope_loads (fail : ¬∃ q, Better G r q) {b : Fin 7 → Face D} {m n : Face D}
    (f : Slope.Rows R x y h b m n) :
    Slope.Growth (mass H) y h b m n ∧
    mass H h y < mass H (b 4) (b 3) ∧ mass H h y < mass H (b 4) (b 5) ∧
    3 * mass H h y < mass H (b 4) (b 3) + mass H (b 4) (b 5) := by
  have blocked : Triple.Blocked R (fun _ => True) (fun _ => True) :=
    ⟨basic_atlas D sph uniq g geo,.all _,fun _ _ ok => fail (from_colour D sph g state ok)⟩
  have m : Slope.Growth (mass H) y h b m n := by
    have q := Slope.growth (slope_cuts D sph uniq g geo) blocked f trivial trivial trivial trivial
    simpa only [show Moment.count (fun _ => True) H = mass H from
      funext fun a => funext fun c => count_all _ a c] using q
  have positive := (opening_loads D sph uniq g geo all state fail).pos
  have hy : 0 < mass H h y := positive (f.core.c.spoke 1)
  have hl : 0 < mass H h (b 6) := positive (f.core.c.spoke 4)
  refine ⟨m,m.progress hy,m.spread hl,?_⟩
  have := m.first
  have := m.outward
  omega

end
end Sphere
end FourColor.Augment.Local.Straight
