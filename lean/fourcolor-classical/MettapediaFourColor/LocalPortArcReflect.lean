import MettapediaFourColor.LocalPortArcSpoke
import MettapediaFourColor.LocalPortArcRequest

/-!
# Reflection inside a single repair

On a symmetric shortened rim, two different incoming words can
use the same strategy. Name the colours of the reflected entry
by whole exterior exchanges. Reversing the reading itself moves
no vertex. This applies to one entry at a time, even when the
quotient used to supply it has no reflection symmetry.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {n s : ℕ} {O : Layout n (s + 2)}
namespace Arc

theorem reflected (angles : Mirror O O) {w v : Word (s + 2)}
    (a b c : Ink) (eq : ∀ i, relabel a b c (w (-i)) = v i)
    (solve : Reaches (Ready O) v) : Reaches (Ready O) w := by
  intro W _ H z cuts p good e
  have path := naming good a b c
  have read : (fun i => (relabel a b c ∘ p) (z (-i))) = v := by
    funext i
    change relabel a b c ((p ∘ z) (-i)) = _
    rw [e,eq]
  obtain ⟨q,r,c',y,h,m⟩ := solve (PlanarCuts.reverse_divides cuts) _
    (Vertex.route_proper good path) read
  refine ⟨q,path.trans r,c',fun i => y (opposite i),?_,?_⟩
  · simpa only [fixed, Function.comp_apply,neg_zero] using
      (show y (opposite (last n)) = q (z (-0)) by rw [fixed]; exact h)
  intro i
  refine ⟨(m _).1,?_,?_⟩
  · have ne := ((m (opposite (i+1))).2.1).symm
    rwa [show opposite (i+1)+1 = opposite i by unfold opposite; abel] at ne
  intro ne u
  obtain ⟨t,eq⟩ := angles.contacts i ne u
  have far : opposite i ≠ last n := by
    intro he
    apply ne
    rw [← fixed,← he]
    unfold opposite
    abel
  simpa only [Function.comp_apply,eq] using (m (opposite i)).2.2 far t

end Arc
end
end FourColor.Augment.Local.Port.Wheel
