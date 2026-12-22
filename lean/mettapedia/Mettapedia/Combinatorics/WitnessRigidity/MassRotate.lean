import Mettapedia.Combinatorics.WitnessRigidity.MassShear

/-!
# Two pivots for a nonlinear plane

If the first direction turns into the second reading, the slides
of the two pivots cost less than six labels. On the zero slice
we recover the two separate tests.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {Y Z : Type*} {n k : ℕ}

theorem Returns.raise {μ ν : Point k → ℚ} {a : ℚ} (h : Returns μ a)
    (l : ∀ t, μ t ≤ ν t) : Returns ν a := by
  intro s b q
  exact (h s b q).trans (sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (l t)
    (pay_pos _).le)

theorem by_size (f : Point 2 → Z) {b : ℚ} (u : 0 ≤ b)
    (c : ∀ z, (#(cell f z) : ℚ) * b ≤ 9) : Returns (share f) b := by
  have t := uniform 2 (show 0 ≤ b / 9 by positivity)
  rw [show (3:ℚ)^2 * (b/9) = b by ring] at t
  apply t.raise
  intro i
  have h := card_pos.mpr (show (cell f (f i)).Nonempty from ⟨i,member f i⟩)
  rw [share,div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
  exact c _

theorem cost (f : Point 2 → Z) (a c d : F)
    (parallel : c = 0 → ∀ z, (#(cell f z) : ℚ) * (price a 0 * price d 0) ≤ 9)
    (turn : c ≠ 0 → 6 ≤ #(univ.image f) ∧ ∀ z, #(cell f z) ≤ 3) :
    Returns (share f) (price a c * price d c) := by
  by_cases t : c = 0
  · rw [t]
    exact by_size f (mul_pos (price_pos _ _) (price_pos _ _)).le (parallel t)
  rw [transverse a c t, transverse d c t]
  exact (six f (turn t).1 (turn t).2).weaken (by norm_num)

theorem Shared.pivots {f : Point n → Y} (h : Shared f)
    (g : Point (n+2) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    (A C D : Point n →ₗ[F] F)
    (parallel : ∀ x, C x = 0 → ∀ z, (#(cell (g ∘ join x) z) : ℚ) *
      (price (1+A x) 0 * price (1+D x) 0) ≤ 9)
    (turn : ∀ x, C x ≠ 0 → 6 ≤ #(univ.image (g ∘ join x)) ∧
        ∀ z, #(cell (g ∘ join x) z) ≤ 3) : Shared g := by
  apply h.lift g read old (fun x => share (g ∘ join x)) (fun _ _ => (share_pos _ _).le)
    (fun _ => exhaust _)
    (fun x => price (1+A x) (C x) * price (1+D x) (C x))
    (fun x => cost _ _ _ _ (parallel x) (turn x))
  intro μ u v
  have j := v.shear u (by positivity) (fun x => 1+A x) C (affine_test A C)
  have r := j.shear (fun x => mul_nonneg (u x) (price_pos _ _).le) (by positivity)
    (fun x => 1+D x) C (affine_test D C)
  simp_rw [mul_assoc] at r
  rw [pow_add,pow_two]
  exact r

end Mettapedia.Combinatorics.WitnessRigidity.Mass
