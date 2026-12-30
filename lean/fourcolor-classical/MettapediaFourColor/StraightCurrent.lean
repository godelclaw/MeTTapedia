import MettapediaFourColor.LocalPortRollingReturns
import MettapediaFourColor.StraightRibbonResidual

/-!
# Comparing every forward contact with the same pentagon pair
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Surround

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G) (six : CubicDualInternallySixConnected G)
include g six
local notation "H" => (dual D sph)
local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

open Vertex.Exchange Vertex.Exchange.Star.Double
open GoertzelV24TwoDefectParity

open Port.Dual.Rolling

variable {r : V → F2} {U : Finset V} (state : Narrow G r U)
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)

local notation "aGeo" => (geometry D sph (unique_edges D sph g (And.left six)) g six)

open Port.Dual.Rolling.Current

structure ReachableEnds {W : Type} {K : SimpleGraph W} [K.LocallyFinite] [Fintype W]
    (T : Data K) (X : W → W → ℤ) : Prop where
  shape : ∀ ⦃S n a b c⦄, Chain K S n a b c → Current.Rule (atTriangle X K a b c)
  origin : ∀ ⦃S a b c⦄, Chain K S 0 a b c → Source (atTriangle X K a b c)
  growth : ∀ ⦃S a b c n i j k⦄, Chain K S 0 a b c → Ray K S a b c n i j k →
    9^n * potential X a b c ≤ 8^n * potential X i j k
  forward : ∀ ⦃S x y a b c n i j k u⦄, Mouth K S x y a b c → Ray K S a b c n i j k →
    K.Adj k u → u ≠ i → u ≠ j → 8 * X a y + 3 * X a c ≤ 8 * X k u
  acyclic : ∀ S, ¬ Current.Circuit T S
  ends : ∀ a ∈ Toll.involved K, ∃ i ∈ Toll.involved K,
    Current.Reach T (fun _ => True) a i ∧
    Current.Terminal T (fun _ => True) (Toll.involved K) i

variable (pass : Current.Passed)
include pass

theorem current_repair {S : Face D → Prop} (net : Current.Circuit B S) :
    ∃ i j, (H).Adj i j ∧ S i ∧ ∀ p, Defect H i j p →
      ∃ q, Vertex.Route (erase H S) p q ∧ Vertex.Proper H q :=
  net.repair pass (ribbon_plane D sph g six) (slope_cuts D sph _ g aGeo)
    (basic_atlas D sph _ g aGeo)

include state all

theorem current_gain {S : Face D → Prop} (net : Current.Circuit B S) :
    ∃ q, Better G r q := by
  obtain ⟨_,_,e,_,fix⟩ := current_repair D sph g six pass net
  obtain ⟨_,start⟩ := open_edge D sph g e all
  obtain ⟨_,_,ok⟩ := fix _ start
  exact from_colour D sph g state ok

theorem current_ends (fail : ¬∃ q, Better G r q) : ReachableEnds B (mass H) := by
  have blocked (S) : Failure (erase H S) H (fun _ => True) :=
    ⟨.all _, fun _ _ ok => fail (from_colour D sph g state ok)⟩
  have none (S) : ¬Current.Circuit B S := fun net =>
    fail (current_gain D sph g six state all pass net)
  have eq : Moment.count (fun _ => True) H = mass H :=
    funext fun a => funext fun c => count_all _ a c
  rw [← eq]
  have pl : Rolling.Plane B := ribbon_plane D sph g six
  exact ⟨fun _ _ _ _ _ path => on_path pass aGeo pl (blocked _) path,
    fun _ _ _ _ path => at_start pass aGeo pl (blocked _) path,
    fun _ _ _ _ _ _ _ _ path ray => (Current.growth pass aGeo pl (blocked _) path ray).2,
    fun _ _ _ _ _ _ _ _ _ _ _ m ray e na nb =>
      Current.contact pass aGeo pl (blocked _) m ray e na nb,
    none, fun _ mem => Current.terminal (none _) mem⟩

end
end Sphere
end FourColor.Augment.Local.Straight
