import MettapediaFourColor.LocalPortFloodExteriorField

/-!
# An untied field on each wheel from a local check on the remaining large faces
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable [H.LocallyFinite] [Finite W] {R : Data H}

theorem fields_of_outside (geo : WheelGeometricDomain.Data R) (surf : Surface H)
    (clear : ∀ d : H.Dart, ¬∃ X : Finset W, X.Nonempty ∧
      ∀ a ∈ X, a ∉ Wheel.core H d.fst ∧ 7 ≤ H.degree a ∧
        TwoOf (Shared H X a) ∧ TwoOf (CloseTo H X a)) :
    WheelFields H := by
  let _ := Fintype.ofFinite W
  intro d
  have off : d.fst ∉ Ports (Wheel.core H d.fst) := fun h => port_iff.mp h (.inl rfl)
  have no : ¬CrowdedOn H (Ports (Wheel.core H d.fst)) := by
    rintro ⟨X,s,n,h⟩
    exact clear d ⟨X,n,fun a m => ⟨port_iff.mp (s m),h a m⟩⟩
  obtain ⟨p,h⟩ := exterior_field surf (sides geo) (square geo) (broad_wheel surf.twice d)
    ⟨_,off⟩ no
  exact ⟨p,fun _ _ e l r => h e (port_iff.mpr l) (port_iff.mpr r)⟩

theorem Startable.fields (space : Startable H) (geo : WheelGeometricDomain.Data R)
    (surf : Surface H) : WheelFields H := by
  rcases space with clear|fields
  · apply fields_of_outside geo surf
    rintro d ⟨X,n,h⟩
    exact clear ⟨X,n,fun a m => (h a m).2⟩
  exact fields

omit [Finite W] in
theorem one_large {v : W} (s : ∀ a, 7 ≤ H.degree a → a = v) : ¬CrowdedHigh H :=
  (loose_of_pair v v (fun a h => .inl (s a h))).uncrowded

end Flood

end
end FourColor.Augment.Local.Port.Height
