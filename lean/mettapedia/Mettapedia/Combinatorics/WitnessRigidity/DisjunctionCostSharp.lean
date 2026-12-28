import Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCostPhase

/-!
# The copy threshold is optimal for seeds rejecting zero
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
open Finset InversionBatches SharedNot GateBudget
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

abbrev Pairs (m : ℕ) := Fin m × Bool → Bool

variable {m k : ℕ}

def pulse (x : Pairs m) := decide (∃ i : Fin m, x (i,false) = true ∧ x (i,true) = false)

def closed (x : Pairs m) : Finset (Fin m) := univ.filter (fun i => x (i,true))

theorem pulse_upper (hk : m < 2^k) :
    Phases (Seen (bits (Fin m × Bool))) (fun x (_ : Unit) => pulse x) (2^k) := by
  refine ⟨fun x => (closed x).card,fun x => lt_of_le_of_lt ?_ hk,?_⟩
  · simpa using card_le_univ (closed x)
  intro x y he
  have hh := seen_bits.mp he
  have h : closed x ⊆ closed y := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,Bool.le_iff_imp.mp (hh _) (mem_filter.mp hi).2⟩
  refine ⟨card_le_card h,fun hc _ => Bool.le_iff_imp.mpr ?_⟩
  simp only [pulse,decide_eq_true_eq]
  rintro ⟨i,hi,ho⟩
  refine ⟨i,Bool.le_iff_imp.mp (hh _) hi,Bool.eq_false_iff.mpr ?_⟩
  intro hn
  have h' : i ∈ closed x := by
    rw [eq_of_subset_of_card_le h hc.ge]
    exact mem_filter.mpr ⟨mem_univ _,hn⟩
  exact Bool.false_ne_true (ho.symm.trans (mem_filter.mp h').2)

def idle (m n : ℕ) : Pairs m := fun p => decide (p.1.val < n)
def firing (m n : ℕ) : Pairs m :=
  fun p => decide (p.1.val < n ∨ (p.1.val = n ∧ p.2 = false))

theorem pulse_lower {b : ℕ}
    (h : Phases (Seen (bits (Fin m × Bool))) (fun x (_ : Unit) => pulse x) b) : m < b := by
  obtain ⟨a,ha,hm⟩ := h
  have h (n : ℕ) (hn : n ≤ m) : n ≤ a (idle m n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have hl : idle m n ≤ firing m n := by
        intro p
        simp [idle,firing,Bool.le_iff_imp]
        tauto
      have hr : firing m n ≤ idle m (n+1) := by
        intro p
        simp only [idle,firing,Bool.le_iff_imp,decide_eq_true_eq]
        omega
      obtain ⟨hle,he⟩ := hm (seen_bits.mpr hr)
      have hlt : a (firing m n) < a (idle m (n+1)) := by
        apply lt_of_le_of_ne hle
        intro heq
        have hx := Bool.le_iff_imp.mp (he heq ())
        have ht : pulse (firing m n) = true := by
          simp only [pulse,decide_eq_true_eq]
          exact ⟨⟨n,hn⟩,by simp [firing],by simp [firing]⟩
        have hh := hx ht
        simp [pulse,idle] at hh
        obtain ⟨_,h₁,h₂⟩ := hh
        exact (not_lt_of_ge h₁) h₂
      exact Nat.succ_le_of_lt (lt_of_le_of_lt
        ((ih (by omega)).trans (hm (seen_bits.mpr hl)).1) hlt)
  exact lt_of_le_of_lt (h m le_rfl) (ha _)

theorem pulse_iff :
    (∃ i n, i ≤ k ∧ Cost (bits (Fin m × Bool)) pulse i n) ↔ m < 2^k := by
  rw [← phases_iff]
  exact ⟨pulse_lower,pulse_upper⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
