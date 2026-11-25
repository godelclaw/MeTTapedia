import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local changes of absolutely summable supported series

A change on a finite set of labels is charged to the incident terms.
The series index may distinguish different terms with the same support.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Combinatorics.PolymerGas

open Finset

/-- The difference of two supported series that agree away from `T` is
bounded by the sum of their incident envelopes through `T`. -/
theorem norm_tsum_sub_le_of_support_agreement
    {ι X E : Type*} [DecidableEq X] [NormedAddCommGroup E] [CompleteSpace E]
    (support : ι → Finset X) (T : Finset X) (a b : ι → E) (w : ι → ℝ)
    (hw : Summable w)
    (ha : ∀ i, ‖a i‖ ≤ w i) (hb : ∀ i, ‖b i‖ ≤ w i)
    (hagree : ∀ i, Disjoint (support i) T → a i = b i) :
    ‖(∑' i, a i) - (∑' i, b i)‖ ≤
      2 * ∑ x ∈ T, ∑' i, if x ∈ support i then w i else 0 := by
  classical
  let incident (x : X) (i : ι) : ℝ := if x ∈ support i then w i else 0
  have hw₀ (i : ι) : 0 ≤ w i := (norm_nonneg _).trans (ha i)
  have hi₀ (x : X) (i : ι) : 0 ≤ incident x i := by
    by_cases hx : x ∈ support i <;> simp [incident, hx, hw₀ i]
  have hi (x : X) : Summable (incident x) :=
    Summable.of_nonneg_of_le (hi₀ x) (fun i => by
      by_cases hx : x ∈ support i <;> simp [incident, hx, hw₀ i]) hw
  have hterm (i : ι) : ‖a i - b i‖ ≤ 2 * ∑ x ∈ T, incident x i := by
    by_cases hd : Disjoint (support i) T
    · rw [hagree i hd, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun x _ => hi₀ x i)
    · obtain ⟨x, hx, hxT⟩ := Finset.not_disjoint_iff.mp hd
      calc
        _ ≤ ‖a i‖ + ‖b i‖ := norm_sub_le _ _
        _ ≤ 2 * w i := by rw [two_mul]; exact add_le_add (ha i) (hb i)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          simpa only [incident, hx, ite_true] using
            single_le_sum (f := fun y => incident y i) (fun y _ => hi₀ y i) hxT
  have hS (A : Finset X) : Summable (fun i => ∑ x ∈ A, incident x i) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih =>
      simp only [sum_insert hx]
      exact (hi x).add ih
  have hn : Summable (fun i => ‖a i - b i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm ((hS T).mul_left 2)
  rw [← (hw.of_norm_bounded ha).tsum_sub (hw.of_norm_bounded hb)]
  calc
    _ ≤ ∑' i, ‖a i - b i‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' i, 2 * ∑ x ∈ T, incident x i := hn.tsum_le_tsum hterm ((hS T).mul_left 2)
    _ = _ := by rw [tsum_mul_left, Summable.tsum_finsetSum (fun x _ => hi x)]

end Mettapedia.Combinatorics.PolymerGas
