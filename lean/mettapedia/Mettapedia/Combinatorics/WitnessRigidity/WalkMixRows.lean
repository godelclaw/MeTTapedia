import Mettapedia.Combinatorics.WitnessRigidity.WalkMixBlock

/-!
# Averaging pointwise bounds over a family of permutations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WalkMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {A B V W : Type} [Fintype A] [Fintype B] [Fintype V] [Fintype W]
variable {p : ℕ} {f : A → V}

theorem rows [Nonempty A] [Nonempty B] {g : B → V} (row : B → A → B)
    (hc : ∀ a, Function.Bijective (fun b => row b a))
    (hr : ∀ b, Near p (g ∘ row b)) : Near p g := by
  constructor
  · obtain ⟨b⟩ := ‹Nonempty B›
    intro v
    obtain ⟨a,ha⟩ := (hr b).onto v
    exact ⟨row b a,ha⟩
  intro S hs
  let T (b : B) := univ.filter (fun a => row b a ∈ S)
  have he : ∑ b, (T b).card = Fintype.card A * S.card := by
    simp only [T,card_filter]
    rw [sum_comm]
    have hh (a : A) : (∑ b, if row b a ∈ S then 1 else 0 : ℕ) = S.card := by
      let e : B ≃ B := Equiv.ofBijective _ (hc a)
      have := Equiv.sum_comp e (fun b => if b ∈ S then 1 else 0 : B → ℕ)
      simpa [e] using this
    simp [hh]
  have hb (b : B) : (p-1) * Fintype.card V * (T b).card ≤ p * Fintype.card A :=
    (hr b).count (T b) (fun a ha c hc => hs _ (mem_filter.mp ha).2 _ (mem_filter.mp hc).2)
  have hh := sum_le_sum (s := (univ : Finset B)) fun b _ => hb b
  rw [← mul_sum,he,sum_const,card_univ,smul_eq_mul] at hh
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := A))
  calc
    _ = (p-1) * Fintype.card V * (Fintype.card A * S.card) := by ring
    _ ≤ _ := hh.trans_eq (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.WalkMix
