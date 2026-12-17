import Mettapedia.Combinatorics.WitnessRigidity.InterpolationMean
import Mettapedia.Combinatorics.WitnessRigidity.ParityWave
import Mettapedia.Combinatorics.WitnessRigidity.ParityMoment

/-!
# From dual moments to the largest atom

Only a pointwise upper bound on the magnitude of the Fourier
coefficients is needed. The bound can charge different permitted
column sets at different frequencies.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {V X I : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [Fintype X] [Fintype I]

omit [Module.Finite F V] in
theorem orthogonal [Fintype (V →ₗ[F] F)] [Module.Projective F V] (v : V) :
    (∑ f : V →ₗ[F] F, wave (f v)) =
      (Fintype.card (V →ₗ[F] F) : ℂ) * hit (v = 0) := by
  by_cases z : v = 0
  · simp [z]
  obtain ⟨g,nz⟩ := Projective.exists_dual_ne_zero F z
  rw [hit_false z,Complex.ofReal_zero,mul_zero]
  let S := ∑ f : V →ₗ[F] F, wave (f v)
  have e : wave (g v) * S = S := by
    unfold S
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft g) _ _ fun f => (wave.map_add_eq_mul _ _).symm
  exact (mul_eq_zero.mp (show (wave (g v) - 1) * S = 0 by rw [sub_mul,e,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr (wave_ne nz))

theorem fourier_bound [Fintype (V →ₗ[F] F)] (L : X → V) (z : V) :
    (3 : ℝ) ^ finrank F V * (𝔼 x, hit (L x = z)) ≤
      ∑ f : V →ₗ[F] F, ‖𝔼 x, wave (f (L x))‖ := by
  have e (x : X) :
      ∑ f : V →ₗ[F] F, wave (f (L x - z)) =
        ((3 : ℝ)^finrank F V : ℝ) * (hit (L x = z) : ℂ) := by
    rw [orthogonal,dualSize,sub_eq_zero]
    simp [F,ZMod.card]
  have eq :
      ∑ f : V →ₗ[F] F, 𝔼 x, wave (f (L x - z)) =
        Complex.ofReal ((3 : ℝ)^finrank F V * (𝔼 x, hit (L x = z))) := by
    rw [← expect_sum_comm,Complex.ofReal_mul,Complex.ofReal_expect,mul_expect]
    exact expect_congr rfl fun x _ => e x
  have nn : 0 ≤ 𝔼 x, hit (L x = z) := expect_nonneg fun _ _ => hit_nonneg _
  have s := norm_sum_le univ (fun f : V →ₗ[F] F => 𝔼 x, wave (f (L x - z)))
  rw [eq,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at s
  simpa only [sub_eq_add_neg,map_add,wave.map_add_eq_mul,← expect_mul,norm_mul,
    AddChar.norm_apply,mul_one] using s

noncomputable def decayRate (t : ℕ) : ℝ := (1 + 2 * 0.867^t)/3

theorem decay_pos (t) : 0 < decayRate t := by unfold decayRate; positivity

theorem Dense.atom {t : ℕ} (ht : 0 < t) {a : I → V} {allow : Finset I → Prop} (hi : Dense F a allow t)
    (N : (V →ₗ[F] F) → ℕ) (charge : ∀ S, allow S → ∀ f, act a S f ≤ N f)
    (L : X → V) (decay : ∀ f : V →ₗ[F] F, ‖𝔼 x, wave (f (L x))‖ ≤ (0.867 : ℝ) ^ N f)
    (z : V) :
    (𝔼 x, hit (L x = z)) ≤ decayRate t ^ finrank F V := by
  let := dualFinite F V
  have cap := hi.moment N charge ht (by norm_num : (0 : ℝ) < 0.867) (by norm_num)
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (3 : ℝ)^finrank F V)
  refine (fourier_bound L z).trans ((sum_le_sum (fun f _ => decay f)).trans (cap.trans ?_))
  rw [← mul_pow]
  apply le_of_eq
  congr 1
  norm_num [F,ZMod.card,decayRate]
  ring

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
