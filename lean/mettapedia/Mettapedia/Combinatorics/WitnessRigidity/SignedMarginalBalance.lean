import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalEvents

/-!
# No strict gain from redistributing local prices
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

variable {I : Type*} [Fintype I]

theorem Legal.price_floor (hz : Legal G k z) (hl : s.card ≤ k)
    {f : (V → A) → ℤ} (hs : Local s f) (b : ℤ)
    (hf : ∀ a, Proper G s a → b ≤ f a) : b * (∑ a, z a) ≤ test z f := by
  have hh : Local s (fun a => f a - b) := fun a c he =>
    congrArg (· - b) (hs a c he)
  have he := hz.price_nonneg hl hh (fun a h => sub_nonneg.mpr (hf a h))
  simpa only [test,mul_sub,sum_sub_distrib,← sum_mul,sub_nonneg,
    mul_comm b (∑ a, z a)] using he

/-- A potential that cancels on every global assignment cannot beat
the specified floors on every legal local assignment if their sum is positive. -/
theorem Legal.balance (hz : Legal G k z)
    (s : I → Finset V) (size : ∀ i, (s i).card ≤ k)
    (f : I → (V → A) → ℤ) (hf : ∀ i, Local (s i) (f i))
    (h : ∀ a, ∑ i, f i a = 0)
    (b : I → ℤ) (hb : ∀ i a, Proper G (s i) a → b i ≤ f i a) :
    ∑ i, b i ≤ 0 := by
  have hl := sum_le_sum (s := univ) (fun i _ =>
    hz.price_floor (size i) (hf i) (b i) (hb i))
  rw [← sum_mul] at hl
  have he : ∑ i, test z (f i) = 0 := by
    simp only [test]
    rw [sum_comm]
    simp only [← mul_sum,h,mul_zero,sum_const_zero]
  rw [he] at hl
  exact nonpos_of_mul_nonpos_left hl hz.positive

theorem Legal.no_strict_gain [Nonempty I] (hz : Legal G k z)
    (s : I → Finset V) (size : ∀ i, (s i).card ≤ k)
    (f : I → (V → A) → ℤ) (hf : ∀ i, Local (s i) (f i))
    (h : ∀ a, ∑ i, f i a = 0) :
    ¬ ∀ i a, Proper G (s i) a → 0 < f i a := by
  intro hp
  have he := hz.balance s size f hf h (fun _ => 1) (fun i a he => hp i a he)
  exact (not_lt.mpr he) (sum_pos (fun _ _ => one_pos) univ_nonempty)

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
