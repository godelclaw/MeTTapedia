import MettapediaFourColor.LocalPortDiameterTravel

/-!
# The reverse trip from a connected diameter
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

theorem rev_checks :
    Reply w5 w4 (ink 1) 5 1 0 2 5 ∧
    Reply w4 w3 (ink 3) 1 4 0 3 0 ∧
    Reply w3 w2 (ink 2) 0 2 1 4 0 ∧
    Reply w2 w1 (ink 1) 0 2 1 3 0 ∧
    Reply w1 w0 (ink 3) 0 3 1 4 0 ∧
    TwoBlocks w0 (ink 3) 1 4 ∧
    (∀ i, change w0 (ink 3) 1 i = w5 i) := by
  decide +kernel

theorem reverse_travel (s : Arena H z p) (path : Vertex.Route H p q) (eq : q ∘ z = w0)
    (link : Axis H z q) :
    let r := play H z q six.reverse
    Vertex.Route H p r ∧ r ∘ z = w0 ∧ ¬Axis H z r := by
  obtain ⟨a,b,c,d,e,g,h⟩ := rev_checks
  have avoid {u : W → Ink} (read : u ∘ z = w0)
      (g : Through H u z (ink 3) 0 3) (f : Through H u z (ink 3) 1 4) : False := by
    obtain ⟨v,x,y⟩ := intersect s.disk (show Across 0 1 3 4 0 by decide +kernel)
      (K := chains H u (ink 3)) (L := chains H u (ink 3))
      (fun _ _ h => h.1) (fun _ _ h => h.1) g f
    have X := two_colours x
    have Y := two_colours y
    rw [show u (z 0) = w0 0 from congrFun read _] at X
    rw [show u (z 1) = w0 1 from congrFun read _] at Y
    exact (show ∀ x : Ink, x = w0 0 ∨ x = w0 0 + ink 3 →
      x = w0 1 ∨ x = w0 1 + ink 3 → False by decide +kernel) _ X Y
  have r1 := path.tail (tick (show ink 3 ≠ 0 by decide +kernel) (z 1))
  have w := (read_change s.ring eq g (avoid eq link)).trans (funext h)
  have v := reply s r1 w a
  have r2 := r1.tail (tick a.1.1 (z 5))
  have u := reply s r2 v b
  have r3 := r2.tail (tick b.1.1 (z 1))
  have t := reply s r3 u c
  have r4 := r3.tail (tick c.1.1 (z 0))
  have y := reply s r4 t d
  have r5 := r4.tail (tick d.1.1 (z 0))
  have r6 := r5.tail (tick e.1.1 (z 0))
  have last := reply s r5 y e
  refine ⟨r6,last,fun l => avoid last l ?_⟩
  unfold Through
  rw [Moment.chains_eq (route_proper s.proper r5)]
  exact force s r5 y e.1

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
