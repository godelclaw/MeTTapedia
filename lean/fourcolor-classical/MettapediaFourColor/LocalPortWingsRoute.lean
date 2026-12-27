import MettapediaFourColor.LocalPortWingsRestore
import MettapediaFourColor.LocalPortWingsRepair
import MettapediaFourColor.StraightEraseFill

/-!
# Recolour the exterior by actual exchanges and fill both wings
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Wings
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

variable [Finite W] {z : Label → W} (geo : WheelGeometricDomain.Data R)
    (h : Chart R z) (inj : Function.Injective z)
include geo h inj

theorem Chart.route (disk : Divides (chartGraph G z) (z ∘ rim))
    {p : W → Ink} (ok : Vertex.Proper (chartGraph G z) p) :
    ∃ f, Vertex.Route (chartGraph G z) p f ∧ Vertex.Proper G f := by
  have w : Proper (p ∘ z ∘ rim) := fun j => ok (h.sides geo inj j)
  obtain ⟨q,r,ready⟩ := repair _ w disk p ok rfl
  obtain ⟨f,t,keep⟩ := h.restore geo inj (Vertex.route_proper ok r) ready
  exact ⟨f,r.trans (Straight.Surround.fill_erased (G := G) (I := support z) keep),t⟩

end Wings
end
end FourColor.Augment.Local.Port.Wheel.Parallel
