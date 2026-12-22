import Mettapedia.Combinatorics.WitnessRigidity.MinorChain
import Mettapedia.Combinatorics.WitnessRigidity.TriangularLayer
import Mettapedia.Combinatorics.WitnessRigidity.TriangularSmall

/-!
# Reduction to the determinant and a lower bound for minimal obstructions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset MvPolynomial Module
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

variable {L : Point k →ₗ[F] Point k} {H : Product k}

theorem top_span (J : Square k (Test k)) {p : Test k} (i : p ∈ space J 0) :
    ∃ c : F, p = c • J.det := by
  induction i using Submodule.span_induction with
  | mem p a =>
    obtain ⟨M,s,u,_,e,rfl⟩ := a
    have q : M = J := by
      apply Matrix.ext
      intro i j
      exact e i (by simp [card_eq_zero.mp u]) j
    exact ⟨1,by rw [q,one_smul]⟩
  | zero => exact ⟨0,by simp⟩
  | add a b _ _ h g =>
    obtain ⟨c,rfl⟩ := h
    obtain ⟨d,rfl⟩ := g
    exact ⟨c+d,by rw [add_smul]⟩
  | smul a b _ h =>
    obtain ⟨c,rfl⟩ := h
    exact ⟨a*c,by rw [mul_smul]⟩

theorem reduction (e : 2 * collisions (Plane.quad L H) ≤ 9 * 3^k)
    (top : (jacobian L H).det ≠ 0 → 2 ≤ (jacobian L H).det.totalDegree →
      Supports (Plane.quad L H) (3^k * rate (jacobian L H).det.totalDegree)) :
    Good (Plane.quad L H) (jacobian L H) := by
  intro d p i z
  rcases Nat.eq_zero_or_pos p.totalDegree with u|u
  · exact constant_minor i z u
  rcases Nat.eq_zero_or_pos d with rfl|a
  · obtain ⟨c,rfl⟩ := top_span _ i
    have a : c ≠ 0 := by intro q; simp [q] at z
    have b : (jacobian L H).det ≠ 0 := by intro q; simp [q] at z
    have m : (c • (jacobian L H).det).totalDegree = (jacobian L H).det.totalDegree := by
      refine le_antisymm (totalDegree_smul_le _ _) ?_
      simpa only [inv_smul_smul₀ a] using totalDegree_smul_le c⁻¹ (c • (jacobian L H).det)
    rw [m,show pay 0 = 1 by simp [pay],mul_one]
    rcases le_or_gt 2 (jacobian L H).det.totalDegree with g|g
    · exact top b g
    exact affine_det b (by omega)
  have w : Supports (Plane.quad L H) (3^k * (2/9)) := by
    apply by_collisions _ (by positivity)
    have t : 2 * (collisions (Plane.quad L H):ℚ) ≤ 9 * 3^k := by exact_mod_cast e
    linarith [mul_le_mul_of_nonneg_left t (show 0 ≤ (3:ℚ)^k by positivity)]
  apply Supports.weaken w
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have l : pay d ≤ pay 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) a
  exact (mul_le_mul l (rate_anti u) (rate_pos _).le (pay_pos _).le).trans (by norm_num [pay,rate])

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  {K : Submodule F V} {B : V →ₗ[F] V →ₗ[F] V}

theorem dimension (laws : ∀ i, 3 ≤ i → i < n → Law i)
    (u : Earlier (finrank F V)) (h : ∀ x y, B x y = B y x)
    (bad : ¬Traced B ⊥ (finrank F V))
    (i : Plane.Stable K B) (l : 0 < finrank F K) :
    n ≤ finrank F K ∧ ∃ x ∈ K, B x x ≠ 0 := by
  obtain ⟨q,v⟩ := Mass.obstruction u h bad i l
  refine ⟨?_,v⟩
  by_contra! p
  have t := advance (smaller u h l) bot_le i h (by rw [finrank_bot,zero_add]) (laws _ q p)
  rw [Nat.sub_add_cancel (Submodule.finrank_le K)] at t
  exact bad t

end Mettapedia.Combinatorics.WitnessRigidity.Minor
