import Mettapedia.Combinatorics.WitnessRigidity.BoundedUniversal
import Mettapedia.Combinatorics.WitnessRigidity.PrefixSmallSets
import Mettapedia.Combinatorics.WitnessRigidity.BoundedLeading

/-!
# Asymptotically sharp list length for the physical prefix language
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead Isolation LabelCover PrefixFormula
open scoped Classical

noncomputable section

variable {K Y : Type*} [Fintype K] {F : K → Finset Y}
variable {U W : Finset K} {S T : Finset Y} {a D t n : ℕ} {i j k z : K} {x y : Y}


variable {Z : Type*} [Fintype Z] {b P q c : ℕ}

theorem Large.list_size (h : Large c q) (ha : 512*P ≤ q^2) :
    c * Fintype.card (Index (q^4) 1 q P) ≤ 3*c*q^4 + q^4 := by
  have he := pow_pos h.pos 2
  have hc : 8*c ≤ q := by have := h.2.1;omega
  have hp : P+1 ≤ q^2 := by omega
  rw [index_size]
  calc
    _ = 3*c*q^4 + (8*c)*q*(P+1) := by ring
    _ ≤ 3*c*q^4 + q*q*q^2 := Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) hp) _
    _ = _ := by ring

/-- Uniform in the header and the slot count. All tests are measured
by their actual cardinalities in the assignment cube. -/
theorem sharp (e : Tag (Fin n) ↪ Bits Z) (h : Large c q)
    (he : 2^n = q^5) (hb : finiteSize n 10 ≤ b)
    (hp : b * (Fintype.card Z + 1) ≤ P) (ha : 512*P ≤ q^2) :
    (c * Fintype.card (Index (q^4) 1 q P) ≤ 3*c*q^4 + q^4 ∧
      ∃ F : Index (q^4) 1 q P → Finset (Bits (Fin n)), Valid (sat e b) F ∧
        (∀ k, (F k).card ≤ q) ∧ Forces e b q F) ∧
    ∀ (K : Type) [Fintype K] (F : K → Finset (Bits (Fin n))),
      Valid (sat e b) F → (∀ k, (F k).card ≤ q) →
      3*c*q^4 ≤ c*Fintype.card K + q^4 := by
  obtain ⟨_,F,hF,_,hm,hf⟩ := full_quintic e hp h.pos he ha
  refine ⟨⟨h.list_size ha,F,hF,hm,hf⟩,?_⟩
  intro K _ G hG hq
  have hv := finite_valid hG (n := 10) (by rwa [Fintype.card_fin])
  exact leading h (by simpa [Bits] using he) hv hq

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
