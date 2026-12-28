import Mettapedia.Combinatorics.WitnessRigidity.NestedCostFamily

/-!
# A single phase number for every output of a shared circuit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {F G : Pool X} {u v : X → ℕ}

def Joint (S F : Pool X) (k s : ℕ) :=
  ∃ i j T, i ≤ k ∧ j ≤ s ∧ Builds (start S) T i j ∧ F ⊆ T

def tag (u : X → ℕ) (f : X → Bool) (x : X) := 2*u x + (f x).toNat

/-- The extra false signal keeps the common cuts available even for an empty demand. -/
def Chart (S F : Pool X) (k b : ℕ) :=
  ∃ u, (∀ x, u x < 2^k) ∧ ∀ f ∈ insert (fun _ => false) F, Tests S (tag u f) (span k) b

theorem tag_lt (hu : ∀ x, u x < 2^k) (f : X → Bool) (x : X) : tag u f x < span k := by
  have := hu x
  rw [span,pow_succ,tag]
  cases f x <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem tag_low (u : X → ℕ) (f : X → Bool) : oddBit (tag u f) = f := by
  funext x
  rw [Bool.eq_iff_iff,oddBit,decide_eq_true_eq,tag,Nat.mul_add_mod]
  cases f x <;> decide

theorem tag_stack (hf : ∀ x, f x = if p x then r x else q x) (u v : X → ℕ) (k : ℕ) :
    tag (stack p u v (2^k)) f = stack p (tag u q) (tag v r) (span k) := by
  funext x
  cases h : p x <;> simp [stack,tag,hf,h,span,pow_succ]
  omega

theorem Chart.more (h : Chart S F k s) (hk : k ≤ i) (hs : s ≤ j) :
    Chart S F i j := by
  obtain ⟨u,hu,ht⟩ := h
  refine ⟨u,fun x => lt_of_lt_of_le (hu x) (Nat.pow_le_pow_right (by decide) hk),?_⟩
  intro f hf t hp hh
  by_cases hl : t < span k
  · exact (ht f hf t hp hl).relax le_rfl hs
  have hz : threshold (tag u f) t = fun _ => false := by
    funext x
    have := tag_lt hu f x
    rw [threshold,decide_eq_false_iff_not]
    omega
  rw [hz]
  exact ⟨0,0,le_rfl,Nat.zero_le _,_,.stop _,mem_union_right _ (by simp [constants])⟩

theorem chart_zero (h : Builds (start S) T 0 a) (hs : F ⊆ T) : Chart S F 0 a := by
  refine ⟨fun _ => 0,fun _ => Nat.zero_lt_one,?_⟩
  intro f hf t ht ht'
  change t < 2 at ht'
  obtain rfl : t = 1 := by omega
  have he : threshold (tag (fun _ => 0) f) 1 = f := by
    funext x
    rw [Bool.eq_iff_iff,threshold,decide_eq_true_eq,tag]
    cases f x <;> decide
  rw [he]
  refine ⟨0,a,le_rfl,le_rfl,T,h,?_⟩
  rcases mem_insert.mp hf with rfl|hf
  · exact h.sub (mem_union_right _ (by simp [constants]))
  exact hs hf

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
