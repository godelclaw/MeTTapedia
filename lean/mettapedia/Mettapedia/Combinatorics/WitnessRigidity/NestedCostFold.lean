import Mettapedia.Combinatorics.WitnessRigidity.NestedCostFill

/-!
# One negation folds the ordered list of cuts in half
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NestedCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {u v : X → ℕ}

def half (n : ℕ) (u : X → ℕ) (x : X) := if u x < n then u x else u x - n

theorem half_lt (h : ∀ x, u x < n+n) (x : X) : half n u x < n := by
  have := h x
  unfold half
  split <;> omega

theorem half_odd (k : ℕ) (u : X → ℕ) :
    oddBit (half (span k) u) = oddBit u := by
  funext x
  rw [Bool.eq_iff_iff,oddBit,oddBit,decide_eq_true_eq,decide_eq_true_eq,half,span,pow_succ]
  split <;> omega

theorem half_step (u : X → ℕ) (n t : ℕ) :
    threshold (half n u) t = binary false
      (binary true (GateBudget.flip (threshold u n)) (threshold u t)) (threshold u (n+t)) := by
  funext x
  rw [Bool.eq_iff_iff,threshold,decide_eq_true_eq]
  simp only [binary,GateBudget.flip,threshold,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,
    Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  unfold half
  split <;> omega

theorem halve (hn : 0 < n) (h : Ready S u (n+n)) :
    ∃ V j, j ≤ (n-1)*2 ∧ Builds S V 1 j ∧ Ready V (half n u) n := by
  let U := insert (GateBudget.flip (threshold u n)) S
  have hm := h n hn (by omega)
  have hc : ∀ t, 0 < t → t < n → Cheap U (threshold (half n u) t) 2 := by
    intro t ht ht'
    rw [half_step]
    exact mux (mem_insert_self _ _) (mem_insert_of_mem (h _ ht (by omega)))
      (mem_insert_of_mem (h _ (by omega) (by omega)))
  obtain ⟨V,j,hj,hv,hr⟩ := fill hn hc
  exact ⟨V,j,hj,.inv hm hv,hr⟩

theorem consume (hu : ∀ x, u x < span k) (h : Ready S u (span k)) :
    ∃ V j, j + 2*k + 4 ≤ 2*span k ∧ Builds S V k j ∧ oddBit u ∈ V := by
  induction k generalizing S u with
  | zero =>
    have he : oddBit u = threshold u 1 := by
      funext x
      have hh : u x < 2 := hu x
      rw [Bool.eq_iff_iff,oddBit,threshold,decide_eq_true_eq,decide_eq_true_eq]
      omega
    rw [he]
    exact ⟨S,0,by decide,.stop _,h _ (by decide) (by decide)⟩
  | succ k ih =>
    rw [twice] at hu h ⊢
    obtain ⟨T,a,ha,ht,hr⟩ := halve (span_pos k) h
    obtain ⟨V,b,hb,hv,ho⟩ := ih (half_lt hu) hr
    rw [half_odd] at ho
    have := span_pos k
    exact ⟨V,a+b,by omega,by simpa [Nat.add_comm] using ht.chain hv,ho⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.NestedCost
