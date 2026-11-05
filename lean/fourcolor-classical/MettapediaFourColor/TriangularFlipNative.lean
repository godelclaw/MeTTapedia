import MettapediaFourColor.TriangularFlipRotation

/-!
# A native diagonal flip with preserved edge identities

The two darts of the diagonal change endpoints; every other dart keeps
its vertex. Four distinct corners suffice even when an exterior edge
already joins the new endpoints. Vertex cycles are transferred, not
assumed, and the two replacement faces are actual triangular orbits.
-/

namespace FourColor.TriangularFlip

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor EulerianSphere EulerianDartGeometry
open GoertzelV24FaceDualConnectedness PermutationCycleTransfer

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D)

def firstLabel : R.D → V := movedLabel R.vertOf (input R d 3) (input R d 1)
def flipLabel : R.D → V := movedLabel (firstLabel R d) (input R d 0) (input R d 4)

variable (geometry : Geometry R) (distinct : Function.Injective (corner R d))
include geometry distinct

theorem first_moving : R.rho (input R d 3) ≠ input R d 3 := by
  rw [rho_input R d geometry, input_three]
  exact fun h => (by decide : oldNext 3 ≠ 0) ((chart_injective R d geometry distinct) h)

theorem second_moving : firstRotation R d (input R d 0) ≠ input R d 0 := by
  rw [firstRotation_input R d geometry distinct, input_zero]
  exact fun h => (by decide : firstNext 0 ≠ 3) ((chart_injective R d geometry distinct) h)

theorem first_label_constant :
    ∀ x, firstLabel R d (firstRotation R d x) = firstLabel R d x :=
  move_label_constant R.rho R.vertOf R.vert_rho (input R d 3) (input R d 1)
    (fun h => (by decide : (1 : Fin 6) ≠ 3) ((input_injective R d geometry distinct) h))

theorem flip_label_constant :
    ∀ x, flipLabel R d (flipRotation R d x) = flipLabel R d x :=
  move_label_constant (firstRotation R d) (firstLabel R d)
    (first_label_constant R d geometry distinct) (input R d 0) (input R d 4)
    (fun h => (by decide : (4 : Fin 6) ≠ 0) ((input_injective R d geometry distinct) h))

theorem first_label_cyclic (x y : R.D) (same : firstLabel R d x = firstLabel R d y) :
    (firstRotation R d).SameCycle x y :=
  move_label_cyclic R.rho R.vertOf geometry.cyclic (input R d 3) (input R d 1)
    (first_moving R d geometry distinct)
    (fun h => (by decide : (1 : Fin 6) ≠ 3) ((input_injective R d geometry distinct) h))
    x y same

theorem flip_label_cyclic (x y : R.D) (same : flipLabel R d x = flipLabel R d y) :
    (flipRotation R d).SameCycle x y :=
  move_label_cyclic (firstRotation R d) (firstLabel R d)
    (first_label_cyclic R d geometry distinct) (input R d 0) (input R d 4)
    (second_moving R d geometry distinct)
    (fun h => (by decide : (4 : Fin 6) ≠ 0) ((input_injective R d geometry distinct) h))
    x y same

theorem flipLabel_eq (x : R.D) :
    flipLabel R d x = if x = d then corner R d 2 else
      if x = R.alpha d then corner R d 3 else R.vertOf x := by
  have different (i j : Fin 6) (h : i ≠ j) : input R d i ≠ input R d j :=
    fun same => h ((input_injective R d geometry distinct) same)
  have first4 : firstLabel R d (input R d 4) = corner R d 3 := by
    simp only [firstLabel, movedLabel, different 4 3 (by decide), ite_false]
    exact chart_target R d geometry 4
  have root : R.vertOf (input R d 1) = corner R d 2 := chart_target R d geometry 1
  change (if x = input R d 0 then firstLabel R d (input R d 4) else firstLabel R d x) = _
  rw [first4]
  simp only [firstLabel, movedLabel, root]
  change (if x = R.alpha d then corner R d 3 else
    if x = R.alpha (R.alpha d) then corner R d 2 else R.vertOf x) = _
  rw [R.alpha_involutive]
  have differentEnds : d ≠ R.alpha d := (R.alpha_fixfree d).symm
  by_cases hd : x = d
  · subst x
    simp [differentEnds]
  · simp [hd]

theorem flip_loopless (x : R.D) : flipLabel R d x ≠ flipLabel R d (R.alpha x) := by
  rw [flipLabel_eq R d geometry distinct, flipLabel_eq R d geometry distinct]
  by_cases hd : x = d
  · subst x
    simp only [ite_true, R.alpha_involutive, R.alpha_fixfree, ite_false]
    exact fun h => (by decide : (2 : Fin 4) ≠ 3) (distinct h)
  · by_cases he : x = R.alpha d
    · subst x
      simp only [R.alpha_fixfree, R.alpha_involutive, ite_true, ite_false]
      exact fun h => (by decide : (3 : Fin 4) ≠ 2) (distinct h)
    · have had : R.alpha x ≠ d := by
        intro same
        apply he
        simpa only [R.alpha_involutive] using congrArg R.alpha same
      have hae : R.alpha x ≠ R.alpha d := fun same => hd (R.alpha.injective same)
      simp only [hd, he, had, hae, ite_false]
      exact R.no_self_loops x

def flipped : RotationSystem V E where
  D := R.D
  edgeOf := R.edgeOf
  vertOf := flipLabel R d
  alpha := R.alpha
  rho := flipRotation R d
  alpha_involutive := R.alpha_involutive
  alpha_fixfree := R.alpha_fixfree
  edge_alpha := R.edge_alpha
  edge_fiber_two := R.edge_fiber_two
  vert_rho := flip_label_constant R d geometry distinct
  outer := R.outer
  no_self_loops := flip_loopless R d geometry distinct

theorem flipped_phi : (flipped R d geometry distinct).phi = flippedFace R d geometry distinct := by
  ext x
  change R.D at x
  change flipRotation R d (R.alpha x) = _
  rw [flipRotation_eq_face R d geometry distinct]
  change flippedFace R d geometry distinct (R.alpha (R.alpha x)) = _
  rw [R.alpha_involutive]
  rfl

theorem flipped_triangular (x : R.D) :
    (flipped R d geometry distinct).phi
      ((flipped R d geometry distinct).phi ((flipped R d geometry distinct).phi x)) = x := by
  simp only [flipped_phi]
  exact flippedFace_cube R d geometry distinct x

theorem flipped_cyclic : VertexRotationCyclic (flipped R d geometry distinct) :=
  flip_label_cyclic R d geometry distinct

end
end FourColor.TriangularFlip
