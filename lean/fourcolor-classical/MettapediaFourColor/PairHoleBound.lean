import MettapediaFourColor.PairHoleCorners

/-!
# An identified pair of ears costs at most five incidences
-/
namespace FourColor.PairHoleStar

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere TriangularFlip

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (five : degree R (R.vertOf d) = 5) (simple : SimpleAt R (R.vertOf d))

local notation "F" => flipped R d geometry five simple
local notation "x" => nextDart R d geometry five simple
local notation "h" => flip_sphere R d geometry five simple
local notation "four₀" => four R d geometry five simple
local notation "n" => neighbour R d
local notation "f" => EulerianFourStar.neighbour (F) (x)

variable (minimum : ∀ v, 4 ≤ degree R v)
  (nonadjacent : ¬ (rotationPrimalGraph R).Adj (neighbour R d 1) (neighbour R d 3))

local notation "lo" => flip_minimum R d geometry five simple minimum
local notation "ok" => legal R d geometry five simple nonadjacent
local notation "S" => PairHoleStar.map R d geometry five simple minimum nonadjacent
local notation "m" => EulerianFourStar.vertexLabel (F) (x) (ok) (f 0)

theorem merged_le (left : degree R (n 1) ≤ 4) (right : degree R (n 3) ≤ 4) :
    degree (S) (m) ≤ 5 := by
  have account := NativeOffCoreFourDegree.merged_degree (F) (x) (h) four₀ lo (ok)
  have increase := raised R d geometry five simple (n 1)
  have fixed := raised R d geometry five simple (n 3)
  have neq : f 3 ≠ n 1 := by
    rw [← neighbour_zero R d geometry five simple,first_corner,fourth_corner]
    exact (corners R d geometry five simple).ne (by decide)
  rw [ite_eq_right neq,ite_eq_left (neighbour_zero R d geometry five simple)] at increase
  rw [first_corner,fourth_corner,ite_eq_right (third_away_corners R d geometry five simple 2),
    ite_eq_right (third_away_corners R d geometry five simple 3)] at fixed
  have sum : degree (S) (m) + 4 = degree (F) (n 1) + degree (F) (n 3) :=
    account.trans (congrArg₂ Nat.add
      (congrArg (degree (F)) (neighbour_zero R d geometry five simple))
      (congrArg (degree (F)) (neighbour_two R d geometry five simple)))
  omega

theorem retained_le (v : EulerianFourStar.FoldVertex (F) (x)) (away : v ≠ m) :
    degree (S) v ≤ degree R v.val := by
  have old := NativeCoreFourUpper.original_away (F) (x) (ok) v away
  have balance := NativeCoreFourUpper.degree_balance (F) (x) (h) four₀ lo (ok) v away
  have changeAt := raised R d geometry five simple v.val
  rw [ite_eq_right old.symm,Nat.add_zero] at changeAt
  rw [NativeOffCoreFourDegree.odd_label (F) (x) (h) four₀ 3 (Or.inr rfl)] at balance
  have le : degree (S) v + 2 * (if f 3 = v.val then 1 else 0) ≤ degree (F) v.val :=
    (Nat.add_le_add_right (Nat.le_add_right _ _) _).trans_eq balance
  by_cases third : f 3 = v.val
  · rw [ite_eq_left third] at changeAt le
    omega
  · rw [ite_eq_right third] at changeAt le
    omega

theorem bound (left : degree R (n 1) ≤ 4) (right : degree R (n 3) ≤ 4)
    (v : EulerianFourStar.FoldVertex (F) (x)) :
    degree (S) v ≤ 5 ∨ degree (S) v ≤ degree R v.val := by
  by_cases away : v = m
  · subst v
    exact .inl (merged_le R d geometry five simple minimum nonadjacent left right)
  · exact .inr (retained_le R d geometry five simple minimum nonadjacent v away)

end
end FourColor.PairHoleStar
