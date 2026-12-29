import MettapediaFourColor.LocalPortExchangePaths
import MettapediaFourColor.LocalPortShiftGain

/-!
# Obstructions at every defective edge of the dual
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open Port.Dual Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
namespace Twin
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {H : SimpleGraph (Face D)} (a : ReadsGraph D H) (g : Geometry G)
  {s : V → F2} {U : Finset V} (state : Narrow G s U)
  {p q : Face D → Ink} {x y : Face D}

include sphere a g state

theorem gain (d : Defect H x y p) (e : ¬Locked H x y p) : ∃ t, Better G s t := by
  obtain ⟨_,ok,_⟩ := route_of_free d e
  exact gain_of_tait g state (a.colour sphere g ok)

/-- A permanent lock forces both ordinary connections and contact
between the two candidate patches. This applies to every colour field
after any number of preparations. The earlier path test also has to
fail for each ordered pair of distinct nonzero shifts. -/
theorem necessary (singles : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (nogain : ¬∃ t, Better G s t) (b : H.Dart) :
    (∃ p, Defect H b.fst b.snd p) ∧
    ∀ p, Defect H b.fst b.snd p →
      Locked H b.fst b.snd p ∧
      ∀ α β, Shift.Basis α β → Shift.Refute H p α β b.snd (· = b.fst) := by
  obtain ⟨has,refute⟩ := Shift.locked sphere a g state singles nogain b
  refine ⟨has,fun p d => ⟨?_,refute p d⟩⟩
  exact Classical.byContradiction fun free => nogain (gain sphere a g state d free)

end Twin

end
end FourColor.Augment.Local.Port.Vertex.Exchange
