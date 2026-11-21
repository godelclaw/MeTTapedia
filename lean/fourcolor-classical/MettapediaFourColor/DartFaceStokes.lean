import Mettapedia.GraphTheory.FourColor.GoertzelV24FaceOrbitIncidence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Stokes cancellation on actual facial dart boundaries

Interior darts cancel in pairs under edge reversal. The remaining oriented
boundary sum equals the sum of facial curls, over any additive commutative
group. In particular this argument never divides a group element by two.
-/
namespace FourColor.DartFaceStokes

open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E A : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [AddCommGroup A] (R : RotationSystem V E)

def boundary (side : OrbitFace R → Prop) : Finset R.D :=
  Finset.univ.filter fun d => side (dartOrbitFace R d) ∧
    ¬side (dartOrbitFace R (R.alpha d))

def curl (w : R.D → A) (f : OrbitFace R) : A :=
  ∑ d ∈ orbitFaceDarts R f, w d

theorem internal_cancel (side : OrbitFace R → Prop) (w : R.D → A)
    (reverse : ∀ d, w (R.alpha d) = -w d) :
    (∑ d : R.D, if side (dartOrbitFace R d) ∧
      side (dartOrbitFace R (R.alpha d)) then w d else 0) = 0 := by
  apply Finset.sum_ninvolution (g := R.alpha)
  · intro d
    by_cases first : side (dartOrbitFace R d) <;>
      by_cases second : side (dartOrbitFace R (R.alpha d)) <;>
      simp only [R.alpha_involutive,first,second,reverse,and_self,ite_true,
        false_and,and_false,ite_false,add_neg_cancel,add_zero]
  · intro d _
    exact R.alpha_fixfree d
  · intro d
    exact Finset.mem_univ _
  · exact R.alpha_involutive

theorem stokes (side : OrbitFace R → Prop) (w : R.D → A)
    (reverse : ∀ d, w (R.alpha d) = -w d) :
    (∑ f ∈ Finset.univ.filter side, curl R w f) =
      ∑ d ∈ boundary R side, w d := by
  have group_faces : (∑ f ∈ Finset.univ.filter side, curl R w f) =
      ∑ d : R.D, if side (dartOrbitFace R d) then w d else 0 := by
    have group := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset R.D)
      (Finset.univ.filter side) (dartOrbitFace R) w
    simpa only [curl,orbitFaceDarts,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.sum_filter] using group
  rw [group_faces]
  have split : (∑ d : R.D, if side (dartOrbitFace R d) then w d else 0) =
      (∑ d ∈ boundary R side, w d) +
        ∑ d : R.D, if side (dartOrbitFace R d) ∧
          side (dartOrbitFace R (R.alpha d)) then w d else 0 := by
    simp only [boundary,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases first : side (dartOrbitFace R d) <;>
      by_cases second : side (dartOrbitFace R (R.alpha d)) <;>
      simp only [first,second,not_true_eq_false,not_false_eq_true,and_self,
        true_and,false_and,ite_true,ite_false,zero_add,add_zero]
  rw [split,internal_cancel R side w reverse,add_zero]

theorem boundary_sum_zero (side : OrbitFace R → Prop) (w : R.D → A)
    (reverse : ∀ d, w (R.alpha d) = -w d)
    (closed : ∀ f, side f → curl R w f = 0) :
    ∑ d ∈ boundary R side, w d = 0 := by
  rw [← stokes R side w reverse]
  apply Finset.sum_eq_zero
  intro f member
  exact closed f (Finset.mem_filter.mp member).2

end
end FourColor.DartFaceStokes
