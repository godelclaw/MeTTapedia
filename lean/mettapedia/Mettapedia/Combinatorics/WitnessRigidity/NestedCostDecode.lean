import Mettapedia.Combinatorics.WitnessRigidity.NestedCostFold

/-!
# Binary size bounds in both directions for nested monotone pieces
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NestedCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {u v : X → ℕ}

def overhead (k : ℕ) := 2 * span k - (2*k + 4)
def total (k s : ℕ) := (span k - 1)*s + overhead k

theorem decode_shared (h : Builds (start S) U 0 s) (hu : ∀ x, u x < span k)
    (ht : Ready U u (span k)) : Budget S (oddBit u) k (s + overhead k) := by
  obtain ⟨V,j,hj,hv,ho⟩ := consume hu ht
  exact ⟨k,s+j,le_rfl,by unfold overhead; omega,V,by simpa using h.chain hv,ho⟩

theorem decode (h : Nested S f k s) : Budget S f k (total k s) := by
  obtain ⟨u,hu,rfl,ht⟩ := h
  obtain ⟨V,j,hj,hv,hr⟩ := assemble (span_pos k) ht
  exact (decode_shared hv hu hr).relax le_rfl (Nat.add_le_add_right hj _)

theorem ordered (h : Tests S u n s) (hu : ∀ x, u x < n) :
    Respects (Seen S) u := by
  intro x y he
  by_contra hn
  have hh : 0 < u x := by omega
  obtain ⟨i,_,hi,_,T,hg,hf⟩ := h _ hh (hu x)
  obtain rfl := Nat.eq_zero_of_le_zero hi
  have hp := Bool.le_iff_imp.mp (hg.preserves ((seen_start _).mpr he) _ hf)
  simp only [threshold,decide_eq_true_eq] at hp
  exact hn (hp le_rfl)

theorem total_le (k s : ℕ) : total k s ≤ span k * (s+2) := by
  unfold total overhead
  rw [Nat.mul_add,Nat.mul_comm _ 2]
  have hh := Nat.mul_le_mul_right s (Nat.sub_le (span k) 1)
  omega

/-- If every bounded rank labelling of the right parity has an
expensive threshold, a small circuit with few NOTs cannot exist. -/
theorem obstruction (h : ∀ u : X → ℕ, (∀ x, u x < span k) → f = oddBit u →
    Respects (Seen S) u → ∃ t, 0 < t ∧ t < span k ∧ ¬ Budget S (threshold u t) 0 (s+k)) :
    ¬ Budget S f k s := by
  intro hc
  obtain ⟨u,hu,he,ht⟩ := encode hc
  obtain ⟨t,h₁,h₂,hn⟩ := h u hu he (ordered ht hu)
  exact hn (ht _ h₁ h₂)

end

end Mettapedia.Combinatorics.WitnessRigidity.NestedCost
