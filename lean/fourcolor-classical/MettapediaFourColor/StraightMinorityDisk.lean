import MettapediaFourColor.LocalPortMinorityDiameter
import MettapediaFourColor.StraightPrismDisk

/-!
# Choice of double openings at a ten-valent centre on the sphere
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

open Fin.NatCast
variable {h : Face D} {n : ℕ} [NeZero n] {p : Face D → Ink}

include g

open Port.Dual.Minority.Fifths

theorem tenth_diameters {z : Fin 10 → Face D} (row : RimAt R h z) (ok : Prism.At H h p) :
    Solved H h z p ∨ ∃ d : Id, ∀ i ≠ d, success H h z p i :=
  diameters row (prism_disk D sph uniq g (by decide : 3 ≤ 10) _ row) ok

theorem tenth_pairs {z : Fin 10 → Face D} (row : RimAt R h z) (ok : Prism.At H h p)
    (no : ¬ Solved H h z p) :
    ∃ k t, Minority.Fifths.Fits t k (p ∘ z) ∧ ∀ i j, Permit t i j →
      Can H h p (z (site k 0 i)) (z (site k 5 j)) :=
  route_pairs row (prism_disk D sph uniq g (by decide : 3 ≤ 10) _ row) ok no

theorem tenth_product {z : Fin 10 → Face D} (row : RimAt R h z) (ok : Prism.At H h p)
    (no : ¬ Solved H h z p) :
    ∃ (k : Id) (e f : Ten.Palette) (q : Ten.Phase × Ten.Phase → Face D → Ink),
      e 0 = p (z (site k 0 0)) ∧ e 1 = p (z (site k 0 4)) ∧
      f 0 = p (z (site k 5 0)) ∧ f 1 = p (z (site k 5 4)) ∧
      Function.Injective q ∧ ∀ t,
        Vertex.Route (erase H (· = h)) p (q t) ∧ Prism.At H h (q t) ∧
        q t ∘ z = weave k (Ten.paint e t.1) (Ten.paint f t.2) := by
  let disk := prism_disk D sph uniq g (by decide : 3 ≤ 10) _ row
  exact independent disk ok (Minority.Fifths.alternative row disk ok no)

end
end Sphere
end FourColor.Augment.Local.Straight
