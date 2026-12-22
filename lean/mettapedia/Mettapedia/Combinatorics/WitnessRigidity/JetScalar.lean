import Mettapedia.Combinatorics.WitnessRigidity.JetWide

/-!
# Adding a nonconstant trit reading at each earlier input

The partition into levels may vary arbitrarily with all old inputs.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset
open scoped Classical

variable {n : ℕ} {Y Z : Type*}

theorem Wide.trit {f : Point n → Y} (h : Wide f)
    (g : Point (n+1) → Z) (read : Z → Y)
    (old : ∀ (x : Point n) (i : F), read (g (Fin.cons i x)) = f x)
    (two : ∀ x : Point n, 2 ≤ #(univ.image (fun i : F => g (Fin.cons i x)))) : Wide g := by
  apply h.refine g read
  intro p a w b t
  refine ⟨lead p,2 * rate (head p), leading a, mul_pos (by norm_num) (rate_pos _),?_,?_⟩
  · have l := rate_anti (degree_le a)
    rw [rate_add] at l
    rw [pow_one]
    linarith
  intro x d u
  refine (le_div_iff₀ (mul_pos (by norm_num) (rate_pos _))).mpr ?_
  have c := tail_bound p x (fun i => g (Fin.cons i x)) w (fun i => t _) u
  have v : (2 : ℚ) ≤ #(univ.image (fun i : F => g (Fin.cons i x))) := by
    exact_mod_cast two x
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v (rate_pos _).le)
    (pay_pos _).le).trans (c.trans (subpart g read b (f x) (fun i => Fin.cons i x) (old x)))

end Mettapedia.Combinatorics.WitnessRigidity.Jet
