import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalScale

/-!
# Testing a signed law with arbitrary local prices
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

def test (z : (V → A) → ℤ) (f : (V → A) → ℤ) := ∑ b, z b * f b

def Local (s : Finset V) (f : (V → A) → ℤ) :=
  ∀ a b, Agrees s a b → f a = f b

variable {f : (V → A) → ℤ}

/-- One representative per nonempty fibre suffices to evaluate a local test. -/
theorem split_test (hs : Local s f) (z : (V → A) → ℤ) (d : V → A) :
    test z f = ∑ a ∈ univ.image (fun a => reset d a s), observe z s a * f a := by
  let r := fun a => reset d a s
  unfold test
  rw [← sum_fiberwise_of_maps_to (g := r) (fun b hb => mem_image_of_mem r hb)
    (fun b => z b * f b)]
  apply sum_congr rfl
  intro a ha
  obtain ⟨b,_,rfl⟩ := mem_image.mp ha
  have he (c : V → A) : r c = r b ↔ Agrees s c (r b) := by
    constructor
    · intro e i hi
      exact (reset_agrees d c s i hi).symm.trans (congrFun e i)
    · intro h
      funext i
      by_cases hi : i ∈ s
      · exact (reset_agrees d c s i hi).trans (h i hi)
      · simp [r,reset,hi]
  rw [observe,sum_mul]
  have hq : univ.filter (fun c => r c = r b) = univ.filter (fun c => Agrees s c (r b)) := by
    ext c
    simp [he]
  change _ = ∑ c ∈ univ with Agrees s c (r b), z c * f (r b)
  rw [← hq]
  exact sum_congr rfl fun c hc => congrArg (z c * ·) (hs c _ ((he c).mp (mem_filter.mp hc).2))

theorem Legal.price_nonneg (hz : Legal G k z) (hl : s.card ≤ k) (hs : Local s f)
    (hf : ∀ b, Proper G s b → 0 ≤ f b) : 0 ≤ test z f := by
  obtain ⟨a,_⟩ := exists_ne_zero_of_sum_ne_zero hz.positive.ne'
  rw [split_test hs z a]
  apply sum_nonneg
  intro b _
  by_cases hb : Proper G s b
  · exact mul_nonneg (hz.nonnegative s hl b) (hf b hb)
  · rw [hz.zero _ hl b hb,zero_mul]

theorem Legal.price_zero (hz : Legal G k z) (hl : s.card ≤ k) (hs : Local s f)
    (hf : ∀ b, Proper G s b → f b = 0) : test z f = 0 := by
  obtain ⟨a,_⟩ := exists_ne_zero_of_sum_ne_zero hz.positive.ne'
  rw [split_test hs z a]
  apply sum_eq_zero
  intro b _
  by_cases hb : Proper G s b
  · rw [hf b hb,mul_zero]
  · rw [hz.zero _ hl b hb,zero_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
