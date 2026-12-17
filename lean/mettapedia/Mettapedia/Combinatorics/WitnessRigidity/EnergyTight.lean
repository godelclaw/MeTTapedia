import Mettapedia.Combinatorics.WitnessRigidity.EnergyBound

/-!
# What equality requires of each individual slope
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [AddCommGroup X]
  [Module F X] [AddCommGroup Y] [Module F Y] [Fintype Y] [DecidableEq Y]
  {P : (I → X) → Y} {w B : X → ℤ}

theorem saturate (h : Quadratic P) (e : Envelope w B)
    (positive : ∀ d l, 0 < |amp w d l|)
    (eq : energy P (weight w) = (∑ x, B x)^(Fintype.card I)) (d : I → X) (f : Y →ₗ[F] F) :
    f (P d - P (-d)) = 0 ∧
    ∀ i, |amp w (d i) (component (slope h f d) i)| = B (d i) := by
  let t (i : I) := |amp w (d i) (component (slope h f d) i)|
  have p (i : I) (_ : i ∈ univ) : 0 < t i := positive _ _
  have g (i : I) (_ : i ∈ univ) : t i ≤ B (d i) := (e _ _).1
  have b : (∏ i, t i) ≤ weight B d := by
    unfold t weight
    gcongr with i
    exact (e _ _).1
  have u : 0 < ∏ i, t i := prod_pos p
  have r : 0 < weight B d := u.trans_le b
  have a := congrArg abs (attain h e eq d f)
  rw [factor h e,abs_mul,abs_prod,abs_of_pos (mul_pos r (by decide))] at a
  change (∏ i, t i) * |tr (f (P d - P (-d)))| = _ at a
  have z : f (P d - P (-d)) = 0 := by
    by_contra nz
    rw [show |tr (f (P d - P (-d)))| = 1 by simp only [tr,nz,↓reduceIte]; decide] at a
    omega
  refine ⟨z,fun i => ?_⟩
  rw [z,show |tr 0| = 2 by decide] at a
  by_contra ne
  have lt : (∏ i, t i) < weight B d := by
    unfold weight
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => B (d j)) (mem_univ i)]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_of_le_of_ne (g i (mem_univ _)) ne)
      (prod_pos fun j _ => p j (mem_univ _))) ?_
    apply mul_le_mul_of_nonneg_left _ ((p i (mem_univ _)).le.trans (g i (mem_univ _)))
    unfold t
    gcongr with j
    exact (e _ _).1
  omega

omit [Fintype Y] [DecidableEq Y] in
theorem zero_dual {v : Y} (h : ∀ f : Y →ₗ[F] F, f v = 0) : v = 0 := by
  by_contra nz
  obtain ⟨f,n⟩ := Projective.exists_dual_ne_zero F nz
  exact n (h f)

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
