import MettapediaFourColor.LocalPortFloodOutsideWheel
import MettapediaFourColor.LocalPortPlateDivide

/-!
# An exterior field for a patch with two internal neighbours per cell
-/
namespace FourColor.Augment.Local.Port.Height.Flood

open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord PlanarCuts
open FourColor.Augment.Local.Port.Wheel Parallel Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} [Finite W] {H : SimpleGraph W} [H.LocallyFinite] {R : Data H}
  {P : Plate} {z : P.Label → W}

def twoInside (P : Plate) : Prop :=
  ∀ c : P.Cell, ∃ i j : P.Cell, i ≠ j ∧ P.AtCell c (P.base i) ∧ P.AtCell c (P.base j)

theorem chart_field (geo : WheelGeometricDomain.Data R) (surf : Surface H)
    (clear : ¬CrowdedHigh H) (h : Chart P R z) (room : P.Boundary)
    (inside : twoInside P) (c : P.Cell) :
    ∃ p, Vertex.Proper (P.chartGraph H z) p := by
  let _ := Fintype.ofFinite W
  let U := Ports {v | P.support z v}
  have drop (i : P.Cell) : z (P.base i) ∉ U :=
    fun m => port_iff.mp m ⟨i,rfl⟩
  have wide : Broad H U := by
    intro x out
    have mem : P.support z x :=
      Classical.byContradiction fun no => out (port_iff.mpr no)
    obtain ⟨i,rfl⟩ := mem
    obtain ⟨j,l,ne,a,b⟩ := inside i
    exact ⟨out,_,drop j,h.adj a,_,drop l,(h.adj b).ne.symm,
      (h.centres geo room).ne ne.symm,.inl (h.adj b)⟩
  obtain ⟨p,proper⟩ := exterior_field surf (sides geo) (square geo) wide
    ⟨_,drop c⟩ (fun e => clear e.global)
  exact ⟨p,fun _ _ e => proper e.2.2 (port_iff.mpr e.1) (port_iff.mpr e.2.1)⟩

end
end FourColor.Augment.Local.Port.Height.Flood
