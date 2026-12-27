import Mettapedia.Combinatorics.WitnessRigidity.LinearBudgetRows

/-!
# The finite linear alternative by one-budget elimination
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
open Finset JointTest
open scoped Classical

variable {I X : Type*} [Fintype X]

noncomputable section

def charge (S : Finset I) (u : I → ℝ) (g : I → X → ℝ) (x : X) :=
  ∑ i ∈ S, u i * g i x

theorem mean_charge (w : X → ℝ) (S : Finset I) (u : I → ℝ) (g : I → X → ℝ) :
    mean w (charge S u g) = ∑ i ∈ S, u i * mean w (g i) := by
  simp only [mean,charge,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

def Consequence (S : Finset I) (g : I → X → ℝ) (f : X → ℝ) :=
  ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → (∀ i ∈ S, mean w (g i) ≤ 0) → mean w f ≤ 0

variable {S : Finset I} {g : I → X → ℝ} {f : X → ℝ}

theorem project {i : I} (h : Consequence (insert i S) g f) :
    Consequence S (fun j => pull (row (g i)) (g j)) (pull (row (g i)) f) := by
  intro w hw hh
  rw [← integrate]
  apply h (push (row (g i)) w) (fun x => sum_nonneg fun z _ => mul_nonneg (hw z) (row_nonneg _ _ _))
  intro j hj
  rw [integrate]
  rcases mem_insert.mp hj with rfl|hs
  · exact sum_nonpos fun z _ => mul_nonpos_of_nonneg_of_nonpos (hw z) (row_pass _ z)
  · exact hh _ hs

theorem residual {i : I} {u : I → ℝ}
    (hu : ∀ z, pull (row (g i)) f z ≤ charge S u (fun j => pull (row (g i)) (g j)) z) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, (f - charge S u g) x ≤ c * g i x := by
  have hh (z) : mean (row (g i) z) (f - charge S u g) ≤ 0 := by
    rw [mean_sub,mean_charge]
    exact sub_nonpos.mpr (hu z)
  apply one_price
  · intro x hx
    simpa only [row_first _ _ hx] using hh (x,x)
  · intro x y hx hy
    simpa only [row_pair _ _ hx hy] using hh (x,y)

theorem covered (h : Consequence S g f) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ ∀ x, f x ≤ charge S u g x := by
  induction S using Finset.induction_on generalizing X with
  | empty =>
    refine ⟨0,fun _ => le_rfl,fun x => ?_⟩
    have hh := h (point x) (by intro y;unfold point;split <;> norm_num) (by simp)
    simpa [at_point,charge] using hh
  | @insert i S hi ih =>
    obtain ⟨u,hn,hu⟩ := ih (project h)
    obtain ⟨c,hc,hx⟩ := residual (i := i) (S := S) (u := u) (f := f) (g := g) hu
    refine ⟨Function.update u i c,?_,?_⟩
    · intro j
      by_cases hj : j = i
      · simpa [hj] using hc
      simpa [hj] using hn j
    intro x
    have he : charge S (Function.update u i c) g x = charge S u g x :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    rw [charge,sum_insert hi,Function.update_self]
    change f x ≤ c * g i x + charge S (Function.update u i c) g x
    rw [he]
    exact sub_le_iff_le_add.mp (hx x)

end

end Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
