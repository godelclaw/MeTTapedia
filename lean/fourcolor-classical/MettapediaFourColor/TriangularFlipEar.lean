import MettapediaFourColor.TriangularFlipGeometry
import MettapediaFourColor.FanHoleSite

/-!
# Peeling an ear from an actual vertex star

A vertex with distinct neighbours and degree at least three supplies the
four distinct corners of a spoke flip. The flip removes that spoke from
the hub, keeps its remaining neighbours distinct, and adds a diagonal
between the two adjacent rim vertices. This is the structural step for
triangulating a hole of arbitrary size.
-/

namespace FourColor.TriangularFlip

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def SimpleAt (v : V) : Prop :=
  ∀ x y : R.D, R.vertOf x = v → R.vertOf y = v →
    R.vertOf (R.alpha x) = R.vertOf (R.alpha y) → x = y

variable (d : R.D) (geometry : Geometry R)
include geometry

theorem no_two_step_return (large : 3 ≤ degree R (R.vertOf d)) :
    R.rho (R.rho d) ≠ d := by
  intro same
  have member : d ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt]
  have powers : (R.rho ^ 2) d = (R.rho ^ 0) d := by simpa [pow_two] using same
  have periods := ((vertex_cycle R geometry (R.vertOf d)).pow_apply_eq_pow_apply member).mp powers
  change 2 % degree R (R.vertOf d) = 0 % degree R (R.vertOf d) at periods
  rw [Nat.mod_eq_of_lt (by omega : 2 < degree R (R.vertOf d)), Nat.zero_mod] at periods
  omega

theorem supplied_corners (simple : SimpleAt R (R.vertOf d))
    (large : 3 ≤ degree R (R.vertOf d)) : Function.Injective (corner R d) := by
  have different (i : Fin 6) : corner R d (sourceIndex i) ≠ corner R d (targetIndex i) := by
    have h := R.no_self_loops (chart R d i)
    rwa [chart_source, chart_target R d geometry] at h
  have opposite : corner R d 2 ≠ corner R d 3 := by
    intro equal
    have a : R.vertOf (input R d 2) = R.vertOf d := chart_target R d geometry 2
    have b : R.vertOf (chart R d 4) = R.vertOf d := chart_source R d 4
    have targets : R.vertOf (R.alpha (input R d 2)) = R.vertOf (R.alpha (chart R d 4)) := by
      change R.vertOf (R.alpha (R.alpha (chart R d 2))) = _
      rw [R.alpha_involutive, chart_source, chart_target R d geometry]
      exact equal
    have same := simple (input R d 2) (chart R d 4) a b targets
    have step := congrArg R.rho same
    rw [rho_input R d geometry] at step
    change d = R.rho (R.rho (R.alpha (R.alpha d))) at step
    rw [R.alpha_involutive] at step
    exact no_two_step_return R d geometry large step.symm
  have h01 : corner R d 0 ≠ corner R d 1 := different 0
  have h02 : corner R d 0 ≠ corner R d 2 := (different 2).symm
  have h03 : corner R d 0 ≠ corner R d 3 := different 4
  have h12 : corner R d 1 ≠ corner R d 2 := different 1
  have h13 : corner R d 1 ≠ corner R d 3 := (different 5).symm
  intro i j same
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (h01 same)
    | exact False.elim (h01 same.symm)
    | exact False.elim (h02 same)
    | exact False.elim (h02 same.symm)
    | exact False.elim (h03 same)
    | exact False.elim (h03 same.symm)
    | exact False.elim (h12 same)
    | exact False.elim (h12 same.symm)
    | exact False.elim (h13 same)
    | exact False.elim (h13 same.symm)
    | exact False.elim (opposite same)
    | exact False.elim (opposite same.symm)

variable (distinct : Function.Injective (corner R d))
include distinct

theorem flipped_hub_degree :
    degree (flipped R d geometry distinct) (R.vertOf d) + 1 = degree R (R.vertOf d) := by
  have count := degree_balance R d geometry distinct (corner R d 0)
  have different (i : Fin 4) (hi : i ≠ 0) : corner R d i ≠ corner R d 0 :=
    fun h => hi (distinct h)
  simp only [ite_true, different 1 (by decide), different 2 (by decide),
    different 3 (by decide), ite_false, Nat.add_zero] at count
  change degree (flipped R d geometry distinct) (R.vertOf d) + 1 =
    degree R (R.vertOf d) at count
  exact count

theorem flipped_hub_fibre (x : R.D) :
    flipLabel R d x = R.vertOf d ↔ R.vertOf x = R.vertOf d ∧ x ≠ d := by
  have c20 : corner R d 2 ≠ corner R d 0 := fun h => (by decide : (2 : Fin 4) ≠ 0) (distinct h)
  have c30 : corner R d 3 ≠ corner R d 0 := fun h => (by decide : (3 : Fin 4) ≠ 0) (distinct h)
  have c10 : corner R d 1 ≠ corner R d 0 := fun h => (by decide : (1 : Fin 4) ≠ 0) (distinct h)
  rw [flipLabel_eq R d geometry distinct]
  by_cases hd : x = d
  · subst x
    simp only [ite_true, ne_eq, not_true_eq_false, and_false, iff_false]
    exact c20
  · by_cases he : x = R.alpha d
    · subst x
      change (if R.alpha d = d then _ else if R.alpha d = R.alpha d then _ else _) = _ ↔ _
      simp only [R.alpha_fixfree, ite_false, ite_true, and_true]
      exact iff_of_false c30 (fun h => c10 h.1)
    · simp only [hd, he, ite_false, ne_eq, not_false_eq_true, and_true]

theorem flipped_hub_simple (simple : SimpleAt R (R.vertOf d)) :
    SimpleAt (flipped R d geometry distinct) (R.vertOf d) := by
  intro x y hx hy same
  change R.D at x y
  obtain ⟨oldx, xd⟩ := (flipped_hub_fibre R d geometry distinct x).mp hx
  obtain ⟨oldy, yd⟩ := (flipped_hub_fibre R d geometry distinct y).mp hy
  have away (x : R.D) (source : R.vertOf x = R.vertOf d) : x ≠ R.alpha d := by
    intro hit
    have bad : R.vertOf d = R.vertOf (R.alpha d) := source.symm.trans (congrArg R.vertOf hit)
    exact R.no_self_loops d bad
  have axd : R.alpha x ≠ d := by
    intro h
    apply away x oldx
    simpa only [R.alpha_involutive] using congrArg R.alpha h
  have ayd : R.alpha y ≠ d := by
    intro h
    apply away y oldy
    simpa only [R.alpha_involutive] using congrArg R.alpha h
  have axe : R.alpha x ≠ R.alpha d := fun h => xd (R.alpha.injective h)
  have aye : R.alpha y ≠ R.alpha d := fun h => yd (R.alpha.injective h)
  change flipLabel R d (R.alpha x) = flipLabel R d (R.alpha y) at same
  rw [flip_label_away R d geometry distinct _ axd axe,
    flip_label_away R d geometry distinct _ ayd aye] at same
  exact simple x y oldx oldy same

omit distinct in
theorem fan_boundary {n : ℕ} [NeZero n] (allowed : n = 5 ∨ n = 6)
    (arity : degree R (R.vertOf d) = n) (simple : SimpleAt R (R.vertOf d)) :
    Function.Injective (FanHoleStar.neighbour (n := n) R d) := by
  intro i j same
  have darts := simple (FanHoleStar.spoke R d i) (FanHoleStar.spoke R d j)
    (FanHoleStar.spoke_source R d i) (FanHoleStar.spoke_source R d j) same
  exact FanHoleStar.spoke_injective R d geometry arity allowed darts

end
end FourColor.TriangularFlip
