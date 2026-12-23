import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeAnchors

/-!
# Each site has a nonzero vertical derivative at one of three centres
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe
variable {I Y : Type*} [DecidableEq I] [Fintype I] [AddCommGroup Y] [Module F Y]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {x : Word I} {i j : I}

theorem Pass.difference (p : Pass L B) (i : I) :
    D L B (anchor (1,0)) i = D L B (anchor (0,1)) i +
      crossTerm B (upright i) (upright i) := by
  have g : (anchor (1,0) : Word I) = anchor (0,1) + ∑ j : I, upright j := by
    funext j
    simp [anchor,upright,Finset.sum_apply,Pi.single_apply]
  have z : crossTerm B (∑ j, upright j) (upright i) = crossTerm B (upright i) (upright i) := by
    simp only [crossTerm,map_sum,LinearMap.sum_apply,← Finset.sum_add_distrib]
    apply sum_eq_single i
    · exact fun _ _ n => p.vertical_pair n
    simp
  change jacobian L B _ (upright i) = jacobian L B _ (upright i) + _
  rw [g,jac_add,z]

theorem Pass.live (p : Pass L B) (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (i : I) : ∃ z, chosen z ∧ D L B (anchor z) i ≠ 0 := by
  by_contra! h
  have a := h (0,1) (Or.inl rfl)
  have b := h (1,0) (Or.inr (Or.inl rfl))
  have c := h (0,-1) (Or.inr (Or.inr rfl))
  rw [p.difference,a,zero_add] at b
  have v : B (upright i) (upright i) = 0 := no_two b
  apply test_zero (i := i) sep (p := 0) (fun _ => by change ((0,0) : F × F) ≠ _ ∧ ((0,0) : F × F) ≠ _; decide) rfl v
  have z : (anchor (0,-1) : Word I) = -anchor (0,1) := by funext k; simp [anchor]
  rw [z] at c
  change jacobian L B _ (upright i) = 0 at a c
  simp only [jacobian,LinearMap.add_apply,LinearMap.flip_apply,map_neg,LinearMap.neg_apply,
    map_zero,add_zero] at a c ⊢
  apply no_two
  linear_combination (norm := abel) a+c

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
