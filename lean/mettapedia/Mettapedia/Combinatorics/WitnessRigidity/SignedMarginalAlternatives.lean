import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalEvents

/-!
# A local obstruction to identities of nonnegative tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

variable {k N : ℕ} {r : Counts V A} {z : (V → A) → ℤ}
variable {G : SimpleGraph V} {Ω : Type*} {D : System Ω A} {m : Ω → ℕ}
variable {read : Finset V → (V → A) → Ω}

variable {I J : Type*} [Fintype I] [Fintype J]

theorem test_sum (z : (V → A) → ℤ) (f : I → (V → A) → ℤ) :
    test z (fun a => ∑ i, f i a) = ∑ i, test z (f i) := by
  simp only [test,mul_sum]
  exact sum_comm

theorem test_mul (z : (V → A) → ℤ) (c : ℤ) (f : (V → A) → ℤ) :
    test z (fun a => c * f a) = c * test z f := by
  rw [test,test,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Each inequality or equation may use its own observed set. The
coefficients of the equations may have either sign. -/
theorem Legal.alternative (hz : Legal G k z)
    (f : I → (V → A) → ℤ) (g : J → (V → A) → ℤ)
    (hf : ∀ i, ∃ s, s.card ≤ k ∧ Local s (f i) ∧ ∀ a, Proper G s a → 0 ≤ f i a)
    (hg : ∀ j, ∃ s, s.card ≤ k ∧ Local s (g j) ∧ ∀ a, Proper G s a → g j a = 0)
    {b : ℤ} (hb : 0 < b) (x : I → ℕ) (y : J → ℤ) :
    ¬ ∀ a, b + ∑ i, (x i : ℤ) * f i a = ∑ j, y j * g j a := by
  intro he
  have ht := congrArg (test z) (funext he)
  have plus (F : (V → A) → ℤ) :
      test z (fun a => b + F a) = (∑ a, z a) * b + test z F := by
    simp [test,mul_add,sum_add_distrib,sum_mul]
  rw [plus,test_sum,test_sum] at ht
  have hl : 0 ≤ ∑ i, test z (fun a => (x i : ℤ) * f i a) := by
    apply sum_nonneg
    intro i _
    obtain ⟨s,hs,hl,hp⟩ := hf i
    rw [test_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hz.price_nonneg hs hl hp)
  have hr : ∑ j, test z (fun a => y j * g j a) = 0 := by
    apply sum_eq_zero
    intro j _
    obtain ⟨s,hs,hl,hp⟩ := hg j
    rw [test_mul,hz.price_zero hs hl hp,mul_zero]
  exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hz.positive hb) hl)) (ht.trans hr)

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
