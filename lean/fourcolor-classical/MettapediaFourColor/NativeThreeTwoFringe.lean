import MettapediaFourColor.NativeEightHubTriangleExclusion
import MettapediaFourColor.NativeOppositeRemote
import MettapediaFourColor.NativeThreeStarColouring
import MettapediaFourColor.NativeThreeStarDegrees
import MettapediaFourColor.NativeTwoFourOddBudget

/-!
# A three-star with two five-valent neighbours on an eight-hub fringe

The third neighbour cannot also lie on the induced even hub rim. Deleting
the three-star makes the two fringe neighbours four-valent. Their actual
degrees pay the odd budget before a coordinated core fold is attempted.
-/
namespace FourColor.NativeThreeTwoFringe

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (simple : NativeSimpleCore.Simple R)
  (geometry : Geometry R) (core : V) (hub : degree R core = 8)
  (fringe : ∀ v, (rotationPrimalGraph R).Adj core v → degree R v = 5)
  (d : R.D) (three : degree R (R.vertOf d) = 3)
  (ordinary : ∀ v, v ≠ core → v ≠ R.vertOf d → degree R v = 5 ∨ degree R v = 6)

local notation "S" => reduced R d geometry three
local notation "P" => project R d geometry three
local notation "C" => P core

include hub three in
theorem deleted_away : R.vertOf d ≠ core := by
  intro same
  rw [same,hub] at three
  omega

include fringe three in
theorem not_near : ¬ (rotationPrimalGraph R).Adj core (R.vertOf d) := by
  intro near
  have five := fringe _ near
  omega

include geometry hub three ordinary in
theorem minimum (v : EulerianDartDeletion.Vertex R (keep R d)) : 4 ≤ degree (S) v := by
  have away := (retained_vertex_iff R d geometry three v.val).mp v.property
  have count := degree_loss R d geometry three v
  by_cases same : v.val = core
  · rw [same,hub] at count
    split_ifs at count <;> omega
  · rcases ordinary v.val same away with five | six
    all_goals split_ifs at count <;> omega

include geometry hub fringe three in
theorem hub_degree : degree (S) (C) = 8 := by
  have count := degree_loss R d geometry three (C)
  rw [project_value R d geometry three core (deleted_away R core hub d three).symm] at count
  have far : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) core :=
    fun edge => not_near R core fringe d three edge.symm
  rw [ite_eq_right far,Nat.add_zero,hub] at count
  exact count

include geometry fringe three in
theorem four_at (i : Fin 3) (near : (rotationPrimalGraph R).Adj core (neighbour R d i)) :
    degree (S) (P (neighbour R d i)) = 4 := by
  have count := neighbour_degree R d geometry three i
  rw [fringe _ near] at count
  omega

include geometry hub three ordinary in
theorem upper (v : EulerianDartDeletion.Vertex R (keep R d)) (away : v ≠ C) :
    degree (S) v ≤ 6 := by
  have different : v.val ≠ core := by
    intro same
    apply away
    exact Subtype.ext (same.trans
      (project_value R d geometry three core (deleted_away R core hub d three).symm).symm)
  have oldAway := (retained_vertex_iff R d geometry three v.val).mp v.property
  have count := degree_loss R d geometry three v
  rcases ordinary v.val different oldAway with five | six
  all_goals split_ifs at count <;> omega

include simple geometry hub fringe three ordinary in
theorem outside : ∃ i : Fin 3, ¬ (rotationPrimalGraph R).Adj core (neighbour R d i) := by
  by_contra absent
  push Not at absent
  have oldMinimum (v : V) (away : v ≠ core) : 3 ≤ degree R v := by
    by_cases same : v = R.vertOf d
    · rw [same,three]
    · rcases ordinary v away same with five | six <;> omega
  exact NativeEightHubTriangleExclusion.supplied R simple geometry core hub fringe oldMinimum
    (neighbour R d 0) (neighbour R d 1) (neighbour R d 2)
    (absent 0) (absent 1) (absent 2)
    (neighbour_adj R d geometry three 0 1 (by decide))
    (neighbour_adj R d geometry three 0 2 (by decide))
    (neighbour_adj R d geometry three 1 2 (by decide))

include geometry hub fringe three in
theorem odd_budget (j : Fin 3) (different : j ≠ 0)
    (first : (rotationPrimalGraph R).Adj core (neighbour R d 0))
    (second : (rotationPrimalGraph R).Adj core (neighbour R d j))
    (upper : ∀ v, v ≠ C → degree (S) v ≤ 6) :
    (NativeCoreParity.oddOutside (S) (C)).card ≤ 10 := by
  have coreValue := project_value R d geometry three core (deleted_away R core hub d three).symm
  have away (i : Fin 3) (near : (rotationPrimalGraph R).Adj core (neighbour R d i)) :
      P (neighbour R d i) ≠ C := by
    intro same
    have equal := congrArg Subtype.val same
    rw [project_value R d geometry three _ (neighbour_away R d i),coreValue] at equal
    exact near.ne equal.symm
  have distinct : P (neighbour R d 0) ≠ P (neighbour R d j) := by
    intro same
    have equal := congrArg Subtype.val same
    rw [project_value R d geometry three _ (neighbour_away R d 0),
      project_value R d geometry three _ (neighbour_away R d j)] at equal
    exact different (neighbour_injective R d geometry three equal).symm
  have paid := NativeTwoFourOddBudget.supplied (S) (sphere_reduced R d geometry three)
    (C) (P (neighbour R d 0)) (P (neighbour R d j)) (away 0 first) (away j second) distinct
    (four_at R geometry core fringe d three 0 first)
    (four_at R geometry core fringe d three j second) upper
  rw [hub_degree R geometry core hub fringe d three] at paid
  exact paid

end
end FourColor.NativeThreeTwoFringe
