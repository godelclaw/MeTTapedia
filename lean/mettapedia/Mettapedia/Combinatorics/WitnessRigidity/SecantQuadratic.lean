import Mettapedia.Combinatorics.WitnessRigidity.SecantSharp

/-!
# The entire minor condition when each Jacobian kernel has at most three points
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Secant
open Finset
open scoped Classical
open Jet Mass Tensor Minor

variable {n : ℕ}

variable {L : Point n →ₗ[F] Point n} {H : Product n}

def Small (L : Point n →ₗ[F] Point n) (H : Product n) : Prop :=
  ∀ x, #(cell (derivative L H x) 0) ≤ 3

theorem Small.energy (b : Small L H) :
    collisions (Plane.quad L H) ≤ 3 * 3^n := by
  rw [collision_sum]
  exact (sum_le_sum (s := univ) (fun x _ => b x)).trans (by simp [Point,mul_comm])

theorem Small.quadratic (b : Small L H) (z : (jacobian L H).det ≠ 0)
    (e : (jacobian L H).det.totalDegree = 2) :
    3 * collisions (Plane.quad L H) ≤ 7 * 3^n := by
  have i : (jacobian L H).det ∈ space (jacobian L H) 0 :=
    Submodule.subset_span ⟨_,∅,by simp,by simp,fun _ _ _ => rfl,rfl⟩
  have step (x : Point n) : #(cell (derivative L H x) 0) ≤
      1 + 2 * ord (jacobian L H).det x := by
    rcases Nat.eq_zero_or_pos (ord (jacobian L H).det x) with t|t
    · simpa [t] using kernel_bound i z x
    exact (b x).trans (by omega)
  rw [collision_sum]
  have r := sum_le_sum (s := univ) (fun x _ => step x)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,
    show Fintype.card (Point n) = 3^n by simp [Point],smul_eq_mul,mul_one] at r
  have t := total_order z
  rw [e] at t
  omega

theorem Small.good (b : Small L H) :
    Good (Plane.quad L H) (jacobian L H) := by
  apply reduction (by have := b.energy; omega)
  intro z l
  rcases l.eq_or_lt with t|t
  · have a : 3 * (collisions (Plane.quad L H):ℚ) ≤ 7 * 3^n := by
      exact_mod_cast b.quadratic z t.symm
    apply from_count _ (h := 2) (by decide)
    rw [← t]
    norm_num [rate]
    linarith
  apply by_collisions _ (mul_pos (by positivity) (rate_pos _))
  have a : (collisions (Plane.quad L H):ℚ) ≤ 3 * 3^n := by exact_mod_cast b.energy
  have w : rate (jacobian L H).det.totalDegree ≤ 1/3 :=
    (rate_anti (show 3 ≤ _ from t)).trans (by norm_num [rate])
  refine (mul_le_mul (mul_le_mul_of_nonneg_left w (by positivity)) a (by positivity)
    (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Mettapedia.Combinatorics.WitnessRigidity.Secant
