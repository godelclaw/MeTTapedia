import Mettapedia.Combinatorics.WitnessRigidity.BoundedTripleCost

/-!
# Finite error bounds for the leading constant three
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead Isolation LabelCover
open scoped Classical

noncomputable section

variable {K Y : Type*} [Fintype K] {F : K → Finset Y}
variable {U W : Finset K} {S T : Finset Y} {a D t n : ℕ} {i j k z : K} {x y : Y}


variable {q c : ℕ}

def Large (c q : ℕ) := 0 < c ∧ 42*c ≤ q ∧ 3*(6*c)^5 ≤ q

theorem Large.pos (h : Large c q) : 0 < q := by
  obtain ⟨_,_,_⟩ := h
  omega

theorem Large.power (h : Large c q) : 3*q^4 < (q/(6*c)+1)^5 := by
  have hc : 0 < 6*c := Nat.mul_pos (by decide) h.1
  have he : q < (q/(6*c)+1)*(6*c) :=
    (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self _)
  apply Nat.lt_of_mul_lt_mul_right
  calc
    3*q^4*(6*c)^5 = 3*(6*c)^5*q^4 := by ring
    _ ≤ q*q^4 := Nat.mul_le_mul_right _ h.2.2
    _ = q^5 := by ring
    _ < ((q/(6*c)+1)*(6*c))^5 := Nat.pow_lt_pow_left he (by decide)
    _ = _ := mul_pow _ _ _

theorem Large.slack (h : Large c q) : 3*c*(q/(6*c)+7) ≤ q := by
  have hh := Nat.mul_div_le q (6*c)
  rw [mul_add,mul_assoc]
  have he : 6*c = 2*(3*c) := by ring
  generalize q/(6*c) = D at *
  have := h.2.1
  rw [he,mul_assoc,mul_assoc 3] at hh
  omega

theorem leading [Fintype Y] (h : Large c q) (he : Fintype.card Y = q^5)
    (hf : IsolatesSmall F 10) (hm : ∀ i, (F i).card ≤ q) :
    3*c*q^4 ≤ c*Fintype.card K + q^4 := by
  by_cases hk : 3*q^4 ≤ Fintype.card K
  · have := Nat.mul_le_mul_left c hk
    rw [← mul_assoc,mul_comm c 3] at this
    omega
  have hp := triple hf (t := 5) (by decide) (by decide) ((lt_of_not_ge hk).trans h.power) hm
  rw [he] at hp
  apply Nat.le_of_mul_le_mul_right _ h.pos
  calc
    _ = c*(3*q^5) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp
    _ = c*Fintype.card K*q + Fintype.card K * (c*(q/(6*c)+7)) := by ring
    _ ≤ c*Fintype.card K*q + (3*q^4)*(c*(q/(6*c)+7)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_of_not_ge hk)) _
    _ = c*Fintype.card K*q + q^4*(3*c*(q/(6*c)+7)) := by ring
    _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h.slack) _

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
