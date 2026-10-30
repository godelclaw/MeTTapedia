import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitExchange

/-!
# Joining two actual permutation cycles

A transposition between different cycles merges them. Every original
same-cycle witness remains valid, while a label constant on the old cycles
remains constant after the join exactly when the two joined labels agree.
These facts are used for native vertex identification before dart deletion.
-/

namespace FourColor.PermutationCycleJoin

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor.GoertzelV24PermutationOrbitSurgery

variable {D : Type*} [Fintype D] [DecidableEq D] (p : Perm D) (a b : D)

include p a b in
/-- In the merge case, none of the original orbit connections is lost. -/
theorem lift_left (apart : ¬ p.SameCycle a b) {x y : D} (same : p.SameCycle x y) :
    (swap a b * p).SameCycle x y := by
  have joined := swap_mul_sameCycle_of_not_sameCycle apart
  have step (x : D) : (swap a b * p).SameCycle x (p x) := by
    have one : (swap a b * p).SameCycle x ((swap a b * p) x) := ⟨1,by simp⟩
    by_cases ha : p x = a
    · have last : (swap a b * p) x = b := by simp [Perm.mul_apply,ha]
      rw [last] at one
      exact one.trans (ha ▸ joined.symm)
    · by_cases hb : p x = b
      · have last : (swap a b * p) x = a := by simp [Perm.mul_apply,hb]
        rw [last] at one
        exact one.trans (hb ▸ joined)
      · simpa only [Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne ha hb] using one
  obtain ⟨n,value⟩ := same.exists_nat_pow_eq
  subst y
  clear same
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact ih.trans (step _)

/-- Right multiplication is the same join at the two successor darts. -/
theorem lift_right (apart : ¬ p.SameCycle a b) {x y : D} (same : p.SameCycle x y) :
    (p * swap a b).SameCycle x y := by
  rw [Equiv.mul_swap_eq_swap_mul]
  apply lift_left p (p a) (p b) _ same
  intro connection
  exact apart connection.of_apply_left.of_apply_right

/-- The two named points lie on the same merged cycle. -/
theorem right_joined (apart : ¬ p.SameCycle a b) :
    (p * swap a b).SameCycle a b := by
  have joined := swap_mul_sameCycle_of_not_sameCycle
    (show ¬ p.SameCycle (p a) (p b) from fun h => apart h.of_apply_left.of_apply_right)
  rw [← Equiv.mul_swap_eq_swap_mul] at joined
  have first : (p * swap a b).SameCycle a (p b) := by
    have h : (p * swap a b).SameCycle a ((p * swap a b) a) := ⟨1,by simp⟩
    simpa only [Perm.mul_apply,Equiv.swap_apply_left] using h
  have last : (p * swap a b).SameCycle b (p a) := by
    have h : (p * swap a b).SameCycle b ((p * swap a b) b) := ⟨1,by simp⟩
    simpa only [Perm.mul_apply,Equiv.swap_apply_right] using h
  exact first.trans (joined.symm.trans last.symm)

omit [Fintype D] in
/-- Label constancy is checked on the joined endpoints, with no colouring
or successful-reconstruction premise. -/
theorem constant_right {W : Type*} (label : D → W)
    (constant : ∀ x, label (p x) = label x) (same : label a = label b) :
    ∀ x, label ((p * swap a b) x) = label x := by
  intro x
  rw [Perm.mul_apply,constant]
  by_cases ha : x = a
  · subst x
    rw [Equiv.swap_apply_left,same]
  · by_cases hb : x = b
    · subst x
      rw [Equiv.swap_apply_right,same]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

end FourColor.PermutationCycleJoin
