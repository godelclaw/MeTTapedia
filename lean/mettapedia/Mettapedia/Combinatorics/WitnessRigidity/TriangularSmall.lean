import Mettapedia.Combinatorics.WitnessRigidity.TriangularRank
import Mettapedia.Combinatorics.WitnessRigidity.TriangularPrice

/-!
# Constant minor combinations and affine Jacobian determinants in any dimension
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset MvPolynomial
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

theorem order_le_degree {p : Test k} (h : p ≠ 0) (x : Point k) : ord p x ≤ p.totalDegree := by
  obtain ⟨v,q,e⟩ := least h x
  rw [← e]
  refine le_trans (show Finsupp.degree v ≤ (shift x p).totalDegree from
    le_totalDegree (mem_support_iff.mpr q)) ?_
  conv_lhs => rw [p.as_sum,map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d l => ?_)
  rw [monomial_eq,Finsupp.prod,map_mul,shift_C,map_prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree l))
  apply sum_le_sum
  intro i _
  rw [map_pow,shift_X]
  refine (totalDegree_pow _ _).trans ?_
  exact (Nat.mul_le_mul_left _ ((totalDegree_add _ _).trans (by simp : _ ≤ 1))).trans
    (by simp)

variable {L : Point k →ₗ[F] Point k} {H : Product k} {d : ℕ} {p : Test k}

theorem constant_minor (i : p ∈ space (jacobian L H) d) (z : p ≠ 0)
    (u : p.totalDegree = 0) :
    Supports (Plane.quad L H) (3^k * pay d * rate p.totalDegree) := by
  have t : collisions (Plane.quad L H) ≤ 3^k * 3^d := by
    rw [collision_sum]
    refine (sum_le_sum (g := fun _ => 3^d) fun x _ => ?_).trans (by simp [Point])
    have e := Nat.eq_zero_of_le_zero ((order_le_degree z x).trans_eq u)
    simpa [e] using kernel_bound i z x
  rw [u,show rate 0 = 1 by simp [rate],mul_one]
  apply by_collisions _ (mul_pos (by positivity) (pay_pos _))
  have a : (collisions (Plane.quad L H):ℚ) ≤ 3^k * 3^d := by exact_mod_cast t
  refine (mul_le_mul_of_nonneg_left a (mul_nonneg (by positivity) (pay_pos _).le)).trans ?_
  rw [pay,mul_mul_mul_comm,← mul_pow _ _ d]
  norm_num

theorem affine_minor (i : p ∈ space (jacobian L H) 0) (z : p ≠ 0)
    (l : p.totalDegree ≤ 1) :
    Supports (Plane.quad L H) (3^k * rate p.totalDegree) := by
  rcases Nat.eq_zero_or_pos p.totalDegree with e|e
  · simpa only [pay,pow_zero,mul_one] using constant_minor i z e
  have q : p.totalDegree = 1 := by omega
  rw [q,show rate 1 = 2/3 by norm_num [rate]]
  apply sparse
  rw [collision_sum]
  have v (x : Point k) : #(cell (derivative L H x) 0) ≤ 1 + 2 * ord p x := by
    have d := (order_le_degree z x).trans l
    have t := kernel_bound i z x
    rcases (show ord p x = 0 ∨ ord p x = 1 by omega) with g|g <;> simpa [g] using t
  have a := sum_le_sum (s := univ) (fun x _ => v x)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,
    show Fintype.card (Point k) = 3^k by simp [Point],smul_eq_mul,mul_one] at a
  have b := total_order z
  rw [q,mul_one] at b
  omega

theorem affine_det (z : (jacobian L H).det ≠ 0) (l : (jacobian L H).det.totalDegree ≤ 1) :
    Supports (Plane.quad L H) (3^k * rate (jacobian L H).det.totalDegree) :=
  affine_minor (Submodule.subset_span ⟨_,∅,by simp,by simp,fun _ _ _ => rfl,rfl⟩) z l

end Mettapedia.Combinatorics.WitnessRigidity.Minor
