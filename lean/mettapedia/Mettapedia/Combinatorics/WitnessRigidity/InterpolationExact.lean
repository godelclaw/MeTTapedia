import Mettapedia.Combinatorics.WitnessRigidity.InterpolationProduct

/-!
# Attainment and independent repetitions

Any optimal collection of single-block readers can be used
unchanged. When every optimum is at least half, the independent
system is optimal even among all mixed additive systems.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

namespace Interpolation

variable {B K : Type*} [Field K] [Fintype B] [DecidableEq B]
  {X : B → Type*} {V : (i : B) → Submodule K (X i → K)}
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
  {f : ∀ i, X i → K} {R : B → Rule V} {S : Finset B} {b : B}

def diagonal (V : (i : B) → Submodule K (X i → K)) (g : ∀ i, V i) (c : B → K) (i : B) : Rule V :=
  ⟨c i,fun j => if j = i then g j else 0⟩

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem diagonal_eval (g : ∀ i, V i) (c : B → K) (i : B) (x : ∀ i, X i) :
    (diagonal V g c i).eval x = c i + (g i).val (x i) := by
  unfold Rule.eval
  rw [sum_eq_single_of_mem i (mem_univ i) (by intro j _ h; simp [diagonal,h])]
  simp [diagonal]

omit [∀ i, Nonempty (X i)] in
theorem diagonal_prob (g : ∀ i, V i) (c : B → K) :
    prob f (diagonal V g c) univ = ∏ i, 𝔼 u, hit (f i u - (g i).val u = c i) := by
  classical
  let h (i) (u : X i) := hit (f i u - (g i).val u = c i)
  have e (x : ∀ i, X i) : hit (correct f (diagonal V g c) univ x) = ∏ i, h i (x i) := by
    by_cases ok : correct f (diagonal V g c) univ x
    · rw [hit_true ok]
      symm
      refine prod_eq_one fun i hi => hit_true ?_
      simpa only [diagonal_eval,sub_eq_iff_eq_add] using ok i hi
    rw [hit_false ok]
    unfold correct at ok
    push Not at ok
    obtain ⟨i,m,no⟩ := ok
    exact (prod_eq_zero m (f := fun i => h i (x i)) (hit_false
      (by simpa only [diagonal_eval,sub_eq_iff_eq_add] using no))).symm
  unfold prob
  simp_rw [e,Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib,Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod]

theorem attained {p : B → ℝ} (low : ∀ i, 1/2 ≤ p i) (high : ∀ i, p i ≤ 1)
    (bound : Single V f p)
    (best : ∀ i, ∃ g ∈ V i, ∃ c : K, (𝔼 u, hit (f i u - g u = c)) = p i) :
    IsGreatest (Set.range fun R : B → Rule V => prob f R univ) (∏ i, p i) := by
  choose g mem c eq using best
  refine ⟨⟨diagonal V (fun i => ⟨g i,mem i⟩) c,?_⟩,?_⟩
  · dsimp only
    rw [diagonal_prob]
    exact prod_congr rfl fun i _ => eq i
  rintro _ ⟨R,rfl⟩
  exact product_bound low high bound _ _

end Interpolation

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
