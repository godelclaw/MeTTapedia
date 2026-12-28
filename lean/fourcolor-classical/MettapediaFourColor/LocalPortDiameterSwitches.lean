import MettapediaFourColor.LocalPortDiameterAxes

/-!
# Counting switches after conjugation by a palette rotation
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

namespace Diameter
open Vertex
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k l : Fin 6}

abbrev SixSteps (H : SimpleGraph W) (p q : W → Ink) :=
  ∃ x y t u v, Vertex.Step H p x ∧ Vertex.Step H x y ∧ Vertex.Step H y t ∧
    Vertex.Step H t u ∧ Vertex.Step H u v ∧ Vertex.Step H v q

theorem motion_six (H : SimpleGraph W) (z : Fin 6 → W) (q : W → Ink) :
    SixSteps H q (motion H z q) := by
  unfold motion
  split
  · exact ⟨_,_,_,_,_,tick (show ink 3 ≠ 0 by decide +kernel) (z 1),
      tick (show ink 1 ≠ 0 by decide +kernel) (z 5),
      tick (show ink 3 ≠ 0 by decide +kernel) (z 1),
      tick (show ink 2 ≠ 0 by decide +kernel) (z 0),
      tick (show ink 1 ≠ 0 by decide +kernel) (z 0),
      tick (show ink 3 ≠ 0 by decide +kernel) (z 0)⟩
  exact ⟨_,_,_,_,_,tick (show ink 3 ≠ 0 by decide +kernel) (z 0),
    tick (show ink 1 ≠ 0 by decide +kernel) (z 0),
    tick (show ink 2 ≠ 0 by decide +kernel) (z 0),
    tick (show ink 3 ≠ 0 by decide +kernel) (z 1),
    tick (show ink 1 ≠ 0 by decide +kernel) (z 5),
    tick (show ink 3 ≠ 0 by decide +kernel) (z 1)⟩

theorem spin_step (h : Vertex.Step H p q) : Vertex.Step H (spin p) (spin q) := by
  obtain ⟨d,nz,r,rfl⟩ := h
  let e := cycle d + cycle 0
  have add (x y) : (x+y = d ↔ cycle x + cycle y = e) :=
    (show ∀ x y d : Ink, x+y = d ↔ cycle x + cycle y = cycle d + cycle 0
      by decide +kernel) x y d
  have eq : chains H (spin p) e = chains H p d := by
    ext x y
    exact and_congr_right (fun _ => (add _ _).symm)
  refine ⟨e,(show ∀ d : Ink, d ≠ 0 → cycle d + cycle 0 ≠ 0
    by decide +kernel) _ nz,r,?_⟩
  funext v
  rw [Vertex.flip,eq]
  simp only [Vertex.flip,spin,Function.comp_apply]
  split
  · exact (show ∀ x d : Ink, cycle (x+d) = cycle x + (cycle d + cycle 0)
      by decide +kernel) _ _
  rfl

theorem spin_six (h : SixSteps H p q) : SixSteps H (spin p) (spin q) := by
  obtain ⟨_,_,_,_,_,a,b,c,d,e,f⟩ := h
  exact ⟨_,_,_,_,_,spin_step a,spin_step b,spin_step c,spin_step d,spin_step e,spin_step f⟩

theorem warp_six {f : (W → Ink) → W → Ink} (h : ∀ q, SixSteps H q (f q)) (q) :
    SixSteps H q (warp f q) := by
  have t := spin_six (spin_six (h (spin q)))
  rwa [spin_three] at t

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
