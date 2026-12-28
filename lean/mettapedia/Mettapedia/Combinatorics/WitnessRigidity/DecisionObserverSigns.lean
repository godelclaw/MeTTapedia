import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverModel

/-!
# Two signed payoff differences under every nonnegative price
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

variable {a b : I → ℝ} {i j : I}

def Coherent (a b : I → ℝ) :=
  ∀ s p, (∀ i, 0 ≤ p i) → 0 ≤ cost s p a * cost s p b

theorem Coherent.symm (h : Coherent a b) : Coherent b a := by
  intro s p hp
  rw [mul_comm]
  exact h s p hp

theorem Coherent.point (h : Coherent a b) (i : I) : 0 ≤ a i * b i := by
  simpa [cost] using h {i} (fun _ => 1) (fun _ => zero_le_one)

theorem Coherent.positive (h : Coherent a b) (hi : 0 ≤ a i + b i) : 0 ≤ a i := by
  by_contra! hn
  exact (h.point i).not_gt (mul_neg_of_neg_of_pos hn (by linarith))

theorem Coherent.negative (h : Coherent a b) (hi : a i + b i ≤ 0) : a i ≤ 0 := by
  by_contra! hn
  exact (h.point i).not_gt (mul_neg_of_pos_of_neg hn (by linarith))

theorem Coherent.balance (h : Coherent a b) (hi : 0 < (a+b) i) (hj : (a+b) j < 0) :
    (a+b) j * a i = (a+b) i * a j := by
  have hn : i ≠ j := by rintro rfl; exact hi.not_ge hj.le
  let p (k : I) := if k = i then -(a+b) j else (a+b) i
  have hp (k) : 0 ≤ p k := by unfold p; split <;> linarith
  let s := ({i,j} : Finset I)
  have he : cost s p a + cost s p b = 0 := by
    rw [cost,cost,← sum_add_distrib]
    simp only [← mul_add,← Pi.add_apply]
    simp [s,p,hn,Ne.symm hn]
    ring
  have hh := h s p hp
  have hz : cost s p a = 0 := by
    rw [show cost s p b = -cost s p a by linarith] at hh
    nlinarith [sq_nonneg (cost s p a)]
  simp [s,p,cost,hn,Ne.symm hn] at hz
  simp only [Pi.add_apply]
  linarith

theorem Coherent.align (h : Coherent a b) (hi : 0 < (a+b) i) (hj : (a+b) j < 0)
    (k : I) : (a+b) k * a i = (a+b) i * a k := by
  rcases lt_trichotomy ((a+b) k) 0 with hk|hk|hk
  · exact h.balance hi hk
  · rw [hk,show a k = 0 from le_antisymm (h.negative hk.le) (h.positive hk.ge)]
    simp
  have he := h.balance hi hj
  have hg := h.balance hk hj
  apply mul_left_cancel₀ hj.ne
  calc
    _ = (a+b) k * ((a+b) j * a i) := by ring
    _ = (a+b) i * ((a+b) k * a j) := by rw [he]; ring
    _ = _ := by rw [← hg]; ring

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
