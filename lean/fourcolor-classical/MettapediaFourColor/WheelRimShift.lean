import MettapediaFourColor.PuncturedStarReturns

/-! Choosing an actual outgoing hub dart shifts the complete indexed rim. -/
namespace FourColor.WheelRimShift

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

variable {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
  (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = n + 5)

include cyclic arity in
theorem rim (start i : Fin (n + 5)) :
    EvenWheelBoundaryReading.petal rotation (WheelNeighborhood.around rotation d start.val) i =
      EvenWheelBoundaryReading.petal rotation d (start + i) := by
  have period : Function.IsPeriodicPt (rotation.vertexRotation : G.Dart → G.Dart) (n + 5) d := by
    change (rotation.vertexRotation : G.Dart → G.Dart)^[n + 5] d = d
    rw [Equiv.Perm.iterate_eq_pow]
    rw [← arity]
    exact FacialStarCompletion.pow_degree rotation cyclic d
  have modular := period.iterate_mod_apply (start.val + i.val)
  rw [Equiv.Perm.iterate_eq_pow,Equiv.Perm.iterate_eq_pow] at modular
  change ((rotation.vertexRotation ^ i.val) ((rotation.vertexRotation ^ start.val) d)).snd =
    ((rotation.vertexRotation ^ (start + i).val) d).snd
  rw [← Equiv.Perm.mul_apply,← pow_add,Fin.val_add,Nat.add_comm i.val start.val,modular]

end FourColor.WheelRimShift
