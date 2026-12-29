import MettapediaFourColor.LocalPortShiftBranch
import MettapediaFourColor.LocalPortTripleGain

/-!
# The path criterion on a cubic sphere
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shift
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {H : SimpleGraph (Face D)} (a : ReadsGraph D H) (g : Geometry G)
  {s : V → F2} {U : Finset V} (state : Narrow G s U)
  {p q : Face D → Ink} {x y : Face D}

include sphere a g state

theorem gain (d : Defect H x y p) (e : H.Adj x y)
    (openPath : ∃ α β, Basis α β ∧ ¬Refute H p α β y (· = x)) :
    ∃ t, Better G s t := by
  obtain ⟨α,β,basis,pass⟩ := openPath
  have yes : ∃ q, Away H p q := by
    by_contra fail
    exact pass ((all_lost d e).mp fail α β basis)
  obtain ⟨q,h⟩ := yes
  exact gain_of_tait g state (a.colour sphere g h.1)

/-- The fields are supplied from actual one-zero flows. Even the most
favourable field, edge and ordering must admit a finite refutation tree
under the no-improvement assumption. -/
theorem locked (singles : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (nogain : ¬∃ t, Better G s t) (b : H.Dart) :
    (∃ p, Defect H b.fst b.snd p) ∧
    ∀ p, Defect H b.fst b.snd p → ∀ α β, Basis α β →
      Refute H p α β b.snd (· = b.fst) := by
  refine ⟨Triple.entry_at sphere a g singles b,?_⟩
  intro p d α β basis
  by_contra pass
  exact nogain (gain sphere a g state d b.adj ⟨α,β,basis,pass⟩)

end
end FourColor.Augment.Local.Port.Dual.Moment.Shift
