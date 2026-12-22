import Mettapedia.Combinatorics.WitnessRigidity.TensorEntropy
import Mettapedia.Combinatorics.WitnessRigidity.MinorQuadratic

/-!
# From collision counts to simultaneous support for all polynomial tests
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset Real
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

variable {Y : Type*}

def collisions {V : Type*} [Fintype V] (f : V → Y) := ∑ x, #(cell f (f x))

theorem by_collisions (f : Point n → Y) {a : ℚ} (p : 0 < a)
    (h : a * collisions f ≤ 3^n * 3^n) : Supports f a := by
  apply uniform_entropy f p
  let d := (3:ℝ)^n
  have v : 0 < (a:ℝ) := by exact_mod_cast p
  have u : 0 < d := by unfold d; positivity
  have b : ∑ x, (#(cell f (f x)) : ℝ) ≤ d * d / a := by
    rw [le_div_iff₀ v, mul_comm]
    unfold d
    unfold collisions at h
    exact_mod_cast h
  have e := Orbit.weighted univ (fun _ => 1) (fun x => (#(cell f (f x)) : ℝ))
    _ d (by simp) (fun x _ => by
      exact_mod_cast card_pos.mpr (show (cell f (f x)).Nonempty from ⟨_,member f x⟩))
    (div_pos (mul_pos u u) v) u (by simp [Point,d]) b
  rw [log_div (mul_pos u u).ne' v.ne',log_mul u.ne' u.ne'] at e
  rw [show log d + log d - log a - log d = log d - log a by ring] at e
  simpa [d] using e

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup Y] [Module F Y]

def derivative (L : V →ₗ[F] Y) (B : V →ₗ[F] V →ₗ[F] Y) (t : V) :=
  L + (B t + B.flip t)

omit [Fintype V] in
theorem midpoint (L : V →ₗ[F] Y) (B : V →ₗ[F] V →ₗ[F] Y) (t d : V) :
    Plane.quad L B (t-d) = Plane.quad L B (t+d) ↔ derivative L B t d = 0 := by
  have e : Plane.quad L B (t+d) - Plane.quad L B (t-d) =
      derivative L B t d + derivative L B t d := by
    simp only [Plane.quad,derivative,map_add,map_sub,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.flip_apply]
    abel
  rw [eq_comm,← sub_eq_zero,e,Cross.Ternary.twice,neg_eq_zero]

theorem collision_sum (L : V →ₗ[F] Y) (B : V →ₗ[F] V →ₗ[F] Y) :
    collisions (Plane.quad L B) = ∑ t, #(cell (derivative L B t) 0) := by
  unfold collisions cell
  simp only [card_filter]
  conv_lhs =>
    arg 2
    ext x
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← Equiv.sum_comp (Equiv.addRight d)]
  apply sum_congr rfl
  intro t _
  have s : t+d+d = t-d := by rw [add_assoc,Cross.Ternary.twice,sub_eq_add_neg]
  simp only [Equiv.coe_addLeft,Equiv.coe_addRight,s,midpoint]

theorem linear_cell (L : V →ₗ[F] Y) (y : Y) : #(cell L y) ≤ #(cell L 0) := by
  by_cases ne : (cell L y).Nonempty
  · obtain ⟨t,b⟩ := ne
    apply card_le_card_of_injOn (fun x => x-t)
    · intro x u
      apply mem_filter.mpr
      exact ⟨mem_univ _, by rw [map_sub,(mem_filter.mp u).2,(mem_filter.mp b).2,sub_self]⟩
    exact fun _ _ _ _ h => sub_left_inj.mp h
  simp [not_nonempty_iff_eq_empty.mp ne]

theorem collision_max (L : V →ₗ[F] Y) (B : V →ₗ[F] V →ₗ[F] Y) :
    collisions (Plane.quad L B) ≤ collisions (Plane.quad 0 B) := by
  rw [collision_sum,collision_sum]
  have count (A : V →ₗ[F] Y) :
      ∑ t, #(cell (derivative A B t) 0) = ∑ d, #(cell (B d + B.flip d) (-A d)) := by
    simp only [cell,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro t _
    have e : derivative A B t d = 0 ↔ (B d + B.flip d) t = -A d := by
      simp only [derivative,LinearMap.add_apply,LinearMap.flip_apply,eq_neg_iff_add_eq_zero]
      rw [add_comm (A d),add_comm (B t d)]
    simp only [e]
  rw [count,count]
  simp only [LinearMap.zero_apply,neg_zero]
  exact sum_le_sum fun d _ => linear_cell _ _

end Mettapedia.Combinatorics.WitnessRigidity.Minor
