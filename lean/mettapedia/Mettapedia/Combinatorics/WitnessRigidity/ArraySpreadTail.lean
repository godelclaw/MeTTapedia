import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesArray

/-!
# A large-intersection bound for spread set systems
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


def through (G : Finset I) (Z : I → Finset J) (T : Finset J) :=
  G.filter fun i => T ⊆ Z i

/-- Repeated sets are allowed. Each index counts once. -/
def Spread (G : Finset I) (Z : I → Finset J) (r : ℕ) :=
  ∀ T, r^T.card * (through G Z T).card ≤ G.card

def collisions (G : Finset I) (Z : I → Finset J) (k : ℕ) (Y : Finset J) :=
  G.filter fun i => k/2 < (Z i ∩ Y).card

theorem Spread.tail (h : Spread G Z r) (hy : Y.card ≤ k) :
    r^(k/2+1) * (collisions G Z k Y).card ≤ 2^k * G.card := by
  let W := Y.powersetCard (k/2+1)
  have he : collisions G Z k Y ⊆ W.biUnion (through G Z) := by
    intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hh
    exact mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨ht.trans inter_subset_right,hc⟩,
      mem_filter.mpr ⟨hi,ht.trans inter_subset_left⟩⟩
  have hw : W.card ≤ 2^k := by
    have := card_le_card (show W ⊆ Y.powerset from fun _ hx =>
      mem_powerset.mpr (mem_powersetCard.mp hx).1)
    rw [card_powerset] at this
    exact this.trans (Nat.pow_le_pow_right (by decide) hy)
  calc
    _ ≤ r^(k/2+1) * ∑ T ∈ W, (through G Z T).card :=
      Nat.mul_le_mul_left _ ((card_le_card he).trans card_biUnion_le)
    _ ≤ ∑ _T ∈ W, G.card := by
      rw [mul_sum]
      exact sum_le_sum fun T ht => by rw [← (mem_powersetCard.mp ht).2]; exact h T
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hw

theorem enough (hk : 0 < k) (hr : (2*b*q)^2 ≤ r) :
    q * b^k * 2^k ≤ r^(k/2+1) := by
  rcases Nat.eq_zero_or_pos q with hq|hq
  · simp [hq]
  rcases Nat.eq_zero_or_pos b with hb|hb
  · simp [hb,zero_pow hk.ne']
  have hh : q ≤ q^k := by
    simpa using Nat.pow_le_pow_right hq (by omega : 1 ≤ k)
  calc
    _ ≤ q^k * b^k * 2^k := by gcongr
    _ = (2*b*q)^k := by rw [mul_pow,mul_pow]; ring
    _ ≤ (2*b*q)^(2*(k/2+1)) := Nat.pow_le_pow_right (by positivity) (by omega)
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left hr _

theorem Spread.rare (h : Spread G Z r) (hy : Y.card ≤ k)
    (hk : 0 < k) (hr : (2*b*q)^2 ≤ r) :
    q * b^k * (collisions G Z k Y).card ≤ G.card := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^k)
  calc
    _ = q * b^k * 2^k * (collisions G Z k Y).card := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (enough hk hr)).trans (h.tail hy)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
