import MettapediaFourColor.TriangularFlipSeparation

/-!
# The cyclic link after peeling an ear

The hub rotation skips exactly the flipped spoke. Every other retained
spoke keeps its old target. Thus polygon ear programs preserve the actual
ordered boundary, not merely its set of vertices.
-/

namespace FourColor.TriangularFlip
open Equiv Equiv.Perm PermutationCycleTransfer
open Mettapedia.GraphTheory.FourColor EulerianSphere
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (distinct : Function.Injective (corner R d))

include geometry distinct

theorem first_hub_rotation (x : R.D) (source : R.vertOf x = R.vertOf d) (kept : x ≠ d) :
    firstRotation R d x = if R.rho x = d then R.rho d else R.rho x := by
  have away : x ≠ input R d 1 := by
    intro same
    have h := (congrArg R.vertOf same).symm.trans source
    simp only [input, chart_target R d geometry] at h
    exact (by decide : (2 : Fin 4) ≠ 0) (distinct h)
  have a : input R d 3 = d := input_three R d
  simp only [firstRotation, move, a, Perm.mul_apply,
    swap_apply_of_ne_of_ne kept away, detach_apply, kept, ite_false]

theorem hub_rotation (x : R.D) (source : R.vertOf x = R.vertOf d) (kept : x ≠ d) :
    (flipped R d geometry distinct).rho x = if R.rho x = d then R.rho d else R.rho x := by
  have away (i : Fin 6) (different : targetIndex i ≠ 0) : x ≠ input R d i := by
    intro same
    have h := (congrArg R.vertOf same).symm.trans source
    simp only [input, chart_target R d geometry] at h
    exact different (distinct h)
  have firstSource : R.vertOf (firstRotation R d x) = R.vertOf d := by
    rw [first_hub_rotation R d geometry distinct x source kept]
    split_ifs <;> simp only [R.vert_rho,source]
  have noReturn : firstRotation R d x ≠ input R d 0 := by
    intro same
    have h := (congrArg R.vertOf same).symm.trans firstSource
    simp only [input, chart_target R d geometry] at h
    exact (by decide : (1 : Fin 4) ≠ 0) (distinct h)
  change flipRotation R d x = _
  simp only [flipRotation, move, Perm.mul_apply,
    swap_apply_of_ne_of_ne (away 0 (by decide)) (away 4 (by decide)),
    detach_apply, away 0 (by decide), noReturn, ite_false]
  exact first_hub_rotation R d geometry distinct x source kept

theorem hub_target (x : R.D) (source : R.vertOf x = R.vertOf d) (kept : x ≠ d) :
    (flipped R d geometry distinct).vertOf ((flipped R d geometry distinct).alpha x) =
      R.vertOf (R.alpha x) := by
  change flipLabel R d (R.alpha x) = R.vertOf (R.alpha x)
  apply flip_label_away R d geometry distinct
  · intro same
    have h : x = R.alpha d := by simpa only [R.alpha_involutive] using congrArg R.alpha same
    exact R.no_self_loops d (source.symm.trans (congrArg R.vertOf h))
  · exact fun same => kept (R.alpha.injective same)

end
end FourColor.TriangularFlip
