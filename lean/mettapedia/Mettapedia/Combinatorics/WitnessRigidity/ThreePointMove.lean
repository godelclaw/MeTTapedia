import Mettapedia.Combinatorics.WitnessRigidity.ThreePointReward

/-!
# Replacing equal masses on an incomparable pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

variable [Fintype X] {p q : X → ℝ}
variable {d : ℝ}

def leftOver (p : X → ℝ) (x y : X) (d : ℝ) :=
  p - d • (point x + point y)

def move (p : X → ℝ) (x y : X) (d : ℝ) :=
  leftOver p x y d + d • (point (x ⊓ y) + point (x ⊔ y))

omit [Fintype X] in
theorem leftOver_range (hp : ∀ a, 0 ≤ p a) (hn : ¬ (x ≤ y ∨ y ≤ x))
    (hd : 0 ≤ d) (hx : d ≤ p x) (hy : d ≤ p y) (a : X) :
    0 ≤ leftOver p x y d a ∧ leftOver p x y d a ≤ p a := by
  have he : x ≠ y := fun h => hn (.inl h.le)
  by_cases ha : a = x
  · subst a
    simp [leftOver,point,he,hx,hd]
  by_cases hb : a = y
  · subst a
    simp [leftOver,point,he.symm,hy,hd]
  simp [leftOver,point,ha,hb,hp]

omit [Fintype X] in
theorem move_nonneg (hr : ∀ a, 0 ≤ leftOver p x y d a) (hd : 0 ≤ d) (a : X) :
    0 ≤ move p x y d a := by
  have h (x : X) : 0 ≤ point x a := by unfold point;split <;> norm_num
  exact add_nonneg (hr a) (mul_nonneg hd (add_nonneg (h _) (h _)))

theorem mean_move (p : X → ℝ) (x y : X) (d : ℝ) (g : X → ℝ) :
    mean (move p x y d) g = mean p g + d * (g (x ⊓ y) + g (x ⊔ y) - (g x + g y)) := by
  have e (q : X → ℝ) : mean q g = mean g q := sum_congr rfl fun _ _ => mul_comm ..
  rw [e,move,leftOver,mean_add,mean_sub,mean_scale,mean_scale,mean_add,mean_add]
  simp only [← e,at_point]
  ring

theorem same_move (h : Same p q) (x y : X) (d : ℝ) : Same p (move q x y d) := by
  intro g hg
  rw [mean_move,h g hg,hg x y,sub_self,mul_zero,add_zero]

theorem move_pass (h : Test f) (hn : ∀ a, 0 < q a → f a ≤ 0)
    (hx : 0 < q x) (hy : 0 < q y) (hd : 0 ≤ d)
    (hr : ∀ a, 0 ≤ leftOver q x y d a ∧ leftOver q x y d a ≤ q a) :
    mean (move q x y d) f ≤ 0 := by
  have hh : mean (leftOver q x y d) f ≤ 0 := by
    refine sum_nonpos fun a _ => ?_
    rcases (hr a).1.eq_or_lt with he|he
    · simp [← he]
    exact mul_nonpos_of_nonneg_of_nonpos he.le (hn a (he.trans_le (hr a).2))
  have he := mul_nonpos_of_nonneg_of_nonpos hd
    (h.pair x y (add_nonpos (hn x hx) (hn y hy)))
  have e (q : X → ℝ) : mean q f = mean f q := sum_congr rfl fun _ _ => mul_comm ..
  rw [e,move,mean_add,mean_scale,mean_add]
  simp only [← e,at_point]
  exact add_nonpos hh he

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
