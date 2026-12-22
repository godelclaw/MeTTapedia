import Mettapedia.Combinatorics.WitnessRigidity.TrioCells

/-!
# A quadratic test supported on a collapsed line
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trio
open Finset MvPolynomial
open scoped Classical
open Jet Mass Tensor Minor

variable {Y : Type*} {f : Point 2 → Y}

theorem parallel : ∀ a b c d : F, a ≠ 0 ∨ b ≠ 0 → a*d = b*c →
    (c = 0 ∧ d = 0) ∨ (c = a ∧ d = b) ∨ (c = -a ∧ d = -b) := by decide

theorem agree (u v : Point 2) (l : u 0 = v 0) (r : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

theorem axis {a b c x : Point 2} (ab : a ≠ b) (t : a+(b+c) = 0)
    (e : (b-a) 0*(x-a) 1 = (b-a) 1*(x-a) 0) : x ∈ ({a,b,c} : Finset (Point 2)) := by
  have v : (b-a) 0 ≠ 0 ∨ (b-a) 1 ≠ 0 := by
    by_contra! h
    exact ab (sub_eq_zero.mp (agree _ 0 h.1 h.2)).symm
  have r : -(b-a) = c-a := by
    linear_combination (norm := abel) -t + Cross.Ternary.third a
  simp only [mem_insert,mem_singleton]
  rcases parallel _ _ _ _ v e with h|h|h
  · exact Or.inl (sub_eq_zero.mp (agree _ 0 h.1 h.2))
  · exact Or.inr (Or.inl (sub_left_inj.mp (agree _ (b-a) h.1 h.2)))
  exact Or.inr (Or.inr (sub_left_inj.mp ((agree _ (-(b-a)) h.1 h.2).trans r)))

def test (a b : Point 2) : Test 2 :=
  1 - (C ((b-a) 0)*(X 1-C (a 1)) - C ((b-a) 1)*(X 0-C (a 0)))^2

theorem nonzero (a b : Point 2) : test a b ≠ 0 := by
  have t : eval a (test a b) = 1 := by simp [test]
  intro z
  simp [z] at t

theorem degree (a b : Point 2) : (test a b).totalDegree ≤ 2 := by
  unfold test
  apply (totalDegree_sub _ _).trans
  refine max_le (by simp) ((totalDegree_pow _ _).trans ?_)
  refine (Nat.mul_le_mul_left _ (show _ ≤ 1 from (totalDegree_sub _ _).trans ?_)).trans
    (by simp)
  apply max_le <;> refine (totalDegree_mul _ _).trans ?_ <;>
    rw [totalDegree_C,zero_add] <;> exact (totalDegree_sub _ _).trans (by simp)

theorem supported {a b c x : Point 2} (ab : a ≠ b) (t : a+(b+c) = 0)
    (h : x ∉ ({a,b,c} : Finset (Point 2))) : eval x (test a b) = 0 := by
  have u : (b-a) 0*(x-a) 1 - (b-a) 1*(x-a) 0 ≠ 0 :=
    sub_ne_zero.mpr (fun e => h (axis ab t e))
  have p : ∀ i : F, i ≠ 0 → 1 - i^2 = 0 := by decide
  simpa [test] using p _ u

end Mettapedia.Combinatorics.WitnessRigidity.Trio
