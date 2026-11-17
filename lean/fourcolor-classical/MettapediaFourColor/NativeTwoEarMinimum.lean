import MettapediaFourColor.NativeTwoEarDeletion

/-!
# Joint ear deletion preserves the minimum-three continuation domain

The two degree losses are computed on the surviving original vertices.
If the core and all affected noncore neighbours have degree at least five,
then removing both ears leaves every actual native degree at least three.
This is a degree calculation on the literal two first-return deletions.
-/
namespace FourColor.NativeTwoEarDeletion

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (a b : R.D) (geometry : Geometry R)
  (firstThree : degree R (R.vertOf a) = 3)
  (secondThree : degree R (R.vertOf b) = 3)
  (different : R.vertOf a ≠ R.vertOf b)
  (common : R.vertOf (R.alpha b) = R.vertOf (R.alpha a))
  (apart : ¬ (rotationPrimalGraph R).Adj (R.vertOf a) (R.vertOf b))

local notation "S" => NativeThreeStar.reduced R a geometry firstThree
local notation "T" => reduced R a b geometry firstThree secondThree different common apart
local notation "c" => R.vertOf (R.alpha a)

theorem degree_balance (v : EulerianDartDeletion.Vertex S
    (keep S (secondDart R a b geometry firstThree different common))) :
    degree T v + (if (rotationPrimalGraph R).Adj (R.vertOf a) v.val.val then 1 else 0) +
      (if (rotationPrimalGraph R).Adj (R.vertOf b) v.val.val then 1 else 0) =
        degree R v.val.val := by
  let d := secondDart R a b geometry firstThree different common
  let g := sphere_reduced R a geometry firstThree
  let three := second_degree R a b geometry firstThree secondThree different common apart
  have first := NativeThreeStar.degree_loss R a geometry firstThree v.val
  have second := NativeThreeStar.degree_loss S d g three v
  have adjacency : (rotationPrimalGraph S).Adj ((S).vertOf d) v.val ↔
      (rotationPrimalGraph R).Adj (R.vertOf b) v.val.val :=
    induced_adjacency R a geometry firstThree _ _
  rw [adjacency] at second
  change degree T v +
    (if (rotationPrimalGraph R).Adj (R.vertOf b) v.val.val then 1 else 0) =
      degree S v.val at second
  omega

theorem minimum_three (minimum : ∀ v, 3 ≤ degree R v)
    (atCore : 5 ≤ degree R c)
    (safe : ∀ v, v ≠ c →
      ((rotationPrimalGraph R).Adj (R.vertOf a) v ∨
        (rotationPrimalGraph R).Adj (R.vertOf b) v) → 5 ≤ degree R v) :
    ∀ v, 3 ≤ degree T v := by
  intro v
  have balance := degree_balance R a b geometry firstThree secondThree different common apart v
  by_cases core : v.val.val = c
  · rw [core] at balance
    split_ifs at balance <;> omega
  · by_cases first : (rotationPrimalGraph R).Adj (R.vertOf a) v.val.val
    · have high := safe _ core (Or.inl first)
      rw [ite_eq_left first] at balance
      split_ifs at balance <;> omega
    · by_cases second : (rotationPrimalGraph R).Adj (R.vertOf b) v.val.val
      · have high := safe _ core (Or.inr second)
        rw [ite_eq_right first,ite_eq_left second] at balance
        omega
      · have low := minimum v.val.val
        rw [ite_eq_right first,ite_eq_right second] at balance
        omega

end
end FourColor.NativeTwoEarDeletion
