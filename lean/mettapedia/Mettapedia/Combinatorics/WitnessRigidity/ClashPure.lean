import Mettapedia.Combinatorics.WitnessRigidity.ClashTable

/-!
# A uniform bound from the homogeneous quadratic part
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy
variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Z] [Module F Z]
  [AddCommGroup Y] [Module F Y] {T : X × Z → Y}

def pure (T : X × Z → Y) (z : Z) := polar T (0,z) (0,z)

theorem pure_diff (t : Quadratic T) (d a : Z) :
    pure T (a+d) - pure T (a-d) = polar T (0,d) (0,a) := by
  let D := ((0,d) : X × Z)
  let A := ((0,a) : X × Z)
  have e : ((0,a+d) : X × Z) = A+D := by simp [A,D]
  have r : ((0,a-d) : X × Z) = A+(-D) := by simp [A,D,sub_eq_add_neg]
  change polar T (0,a+d) (0,a+d) - polar T (0,a-d) (0,a-d) = polar T D A
  rw [e,r,t.left,t.left,t,t,t,t]
  rw [t.neg A D,t.neg (-D) D,symmetric (-D) A,symmetric (-D) D,t.neg A D,t.neg D D,symmetric A D]
  have k := triple (polar T D A)
  linear_combination (norm := abel) k

variable [Fintype Z] {R : X × Z → F}

theorem upper (t : Quadratic R) (x : X) :
    corr (family R x) (family R x) ≤ corr (pure R) (pure R) := by
  classical
  unfold corr
  rw [← Fintype.sum_prod_type (fun p : Z × Z => tr (family R x p.1 - family R x p.2)),
    ← Fintype.sum_prod_type (fun p : Z × Z => tr (pure R p.1 - pure R p.2)),
    ← Equiv.sum_comp (chord Z),← Equiv.sum_comp (chord Z) (fun p => tr (pure R p.1 - pure R p.2)),
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [chord,Equiv.coe_fn_mk,difference_sum t,pure_diff t]
  apply sum_le_sum
  intro d _
  change _ ≤ ∑ a, tr (second t d a)
  by_cases b : d ∈ radical t
  · have g := LinearMap.mem_ker.mp b
    change second t d = 0 at g
    simp only [b,↓reduceIte,g,LinearMap.zero_apply,sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (tr_abs _)) (by positivity)
  have ne : second t d ≠ 0 := by simpa [radical] using b
  obtain ⟨a,n⟩ := DFunLike.ne_iff.mp ne
  have v := vanish (second t d) (map_add _) ⟨a,n⟩ 0
  simp only [zero_add] at v
  simp [b,v]

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
