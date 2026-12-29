import MettapediaFourColor.LocalPortExchangeTest
import MettapediaFourColor.StraightIsolatedGain

/-!
# Every adjacent pair supplies a prescribed field with four detours or a gain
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

/-- All routes below use the original graph with just the two
centres isolated. The existence assertion prevents an empty test. -/
structure Screen {W : Type} {J : SimpleGraph W} [J.LocallyFinite] (R : Data J)
    (x y : W) (z : Fin 8 → W) : Prop where
  chart : disk.Chart R z
  first : z 0 = x
  last : z 1 = y
  distinct : Function.Injective z
  field : ∃ p, Vertex.Proper (disk.chartGraph J z) p
  supply : ∀ p, Vertex.Proper (disk.chartGraph J z) p →
    ∃ q, Vertex.Route (disk.chartGraph J z) p q ∧ Held J z q
  all : ∀ p, Vertex.Proper (disk.chartGraph J z) p → p ∘ z = Star.Double.sample → Held J z p

variable (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  {s : V → F2} {U : Finset V} (state : Narrow G s U)
  {x y : Face D} {z : Fin 8 → Face D} {p : Face D → Ink}

include state in
theorem detour_gain (h : disk.Chart B z) (ok : Vertex.Proper (disk.chartGraph H z) p)
    (e : p ∘ z = Star.Double.sample) (miss : ¬Star.Double.Four H p z) : ∃ t, Better G s t := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  obtain ⟨q,r⟩ := escape geo h ok e miss
  exact gain_of_tait g state (inc.colour sph g r)

include state all in
theorem detour_supply (no : ¬∃ t, Better G s t)
    (d : (H).Adj x y) (l : (H).degree x = 5) (r : (H).degree y = 5) :
    ∃ z, Screen B x y z := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  have blank : ¬∃ q, Vertex.Proper H q :=
    fun ⟨_,q⟩ => no (gain_of_tait g state (inc.colour sph g q))
  obtain ⟨z,h,e,f⟩ := Star.Double.read geo d l r
  have sep := plate_divides D sph (unique_edges D sph g six.1) g geo h room Star.Double.joined
  refine ⟨z,h,e,f,Star.Double.distinct geo h,?_,fun _ => in_class geo h blank sep,
    fun _ => held geo h blank⟩
  let t : (H).Dart := ⟨(x,y),d⟩
  obtain ⟨p,o⟩ := Triple.entry_at sph inc g all t
  refine ⟨p,?_⟩
  intro i j m c
  rcases o.2 m.2.2 c with ⟨a,_⟩|⟨a,_⟩
  · exact m.1 ⟨(0 : Fin 2),e.trans a.symm⟩
  exact m.1 ⟨(1 : Fin 2),f.trans a.symm⟩

/-- The five pairs have disjoint centres. Different pairs need not
have disjoint exteriors or the same starting colouring. -/
def Screens {W : Type} {J : SimpleGraph W} [J.LocallyFinite] (R : Data J) :=
  ∃ w : Fin 5 × Bool ↪ W, ∀ i, ∃ z, Screen R (w (i,false)) (w (i,true)) z

include state all in
theorem screens (contacts : Toll.Contacts H) :
    (∃ t, Better G s t) ∨ Screens B := by
  by_cases win : ∃ t, Better G s t
  · exact .inl win
  obtain ⟨w,u,e⟩ := contacts.pairs
  have five (i) := (Finset.mem_filter.mp (u i)).2
  exact .inr ⟨w,fun i => detour_supply D sph g six all state win (e i) (five _) (five _)⟩

end
end Sphere
end FourColor.Augment.Local.Straight
