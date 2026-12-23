import Mettapedia.Combinatorics.WitnessRigidity.LocalProbeExample

/-!
# Exactly nine of the thirty-six sign centres detect the example
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn


theorem mem_fails {I Y : Type*} [DecidableEq I] [Fintype I] [AddCommGroup Y] [Module F Y]
    {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {x : Word I} :
    x ∈ fails L B ↔ x ∈ sample I ∧ ∃ i, active L B i x := mem_filter

theorem example_density : (sample Bool).card = 36 ∧ (fails simple together).card = 9 := by
  let S := (univ : Finset (Word Bool)).filter fun x => total x false ≠ 0 ∧ total x true ≠ 0
  have e : sample Bool = S := by
    ext x
    rw [mem_sample]
    unfold S
    rw [mem_filter]
    simp [signs,total,Bool.forall_bool]
  have h : fails simple together = S.filter fun x => total x false = 1 ∧ total x true = 1 := by
    ext x
    rw [mem_fails,mem_filter,← e]
    apply and_congr_right
    intro m
    simp [example_active x (mem_sample.mp m)]
  rw [h,e]
  unfold S
  decide +kernel

end Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
