import MettapediaFourColor.StraightPoleFiveNeeded
import MettapediaFourColor.LocalPortFloodLowOutside

/-!
# A single low petal starts both whole wheels and exposed arcs
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood Port.Height Port.Wheel Port.Dual Port

attribute [local instance] Classical.propDecidable
variable [Fintype W]

/-- A low petal suffices to start the wheel, even at a large hub. -/
def LowWheels (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃x z⦄, G.Adj x z → G.degree z ≤ 6 → ∃ p, Vertex.Proper (Wheel.puncture G x) p

/-- On an arc the low petal must be different from the exposed one. -/
def LowArcs (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → z ≠ y → G.degree z ≤ 6 →
    ∃ p, Vertex.Proper (Arc.graph G x y) p

theorem low_wheels (surf : Surface G) (erase : EraseLow G) : LowWheels G := by
  intro x z xz small
  have off : z ∉ Ports (Wheel.core G x) := fun h => port_iff.mp h (.inr xz)
  obtain ⟨p,hp⟩ := erase.outside surf small xz.symm off
    (fun h => port_iff.mp h (.inl rfl))
  exact ⟨p,fun _ _ e => hp e.2.2 (port_iff.mpr e.1) (port_iff.mpr e.2.1)⟩

theorem low_arcs (surf : Surface G) (erase : EraseLow G) : LowArcs G := by
  intro x y z xy xz ne small
  have off : z ∉ Ports {i | Arc.hidden G x y i} :=
    fun m => port_iff.mp m ⟨.inr xz, ne⟩
  obtain ⟨p,hp⟩ := erase.outside surf small xz.symm off
    (fun h => port_iff.mp h ⟨.inl rfl,xy.ne⟩)
  exact ⟨p,fun _ _ e => hp e.2.2 (port_iff.mpr e.1) (port_iff.mpr e.2.1)⟩

omit [Fintype W] in
theorem low_of_wheels (start : WheelFields G) : LowWheels G := by
  intro x z e _
  obtain ⟨p,hp⟩ := start ⟨(x,z),e⟩
  exact ⟨p,fun _ _ a => hp a.2.2 a.1 a.2.1⟩

omit [Fintype W] in
theorem low_of_arcs (start : Sphere.ArcFields G) : LowArcs G :=
  fun _ _ _ e _ _ _ => start e

end
end FourColor.Augment.Local.Straight.Surround
