import Mettapedia.Combinatorics.WitnessRigidity.ThresholdCostRepeat

/-!
# A nonmonotone vote with prescribed endpoints
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {m t q : ℕ}

abbrev Ballot (m : ℕ) := Fin m × Fin 3 → Bool

def yes (x : Ballot m) : Finset (Fin m) :=
  univ.filter (fun i => (x (i,0) && !x (i,1)) || x (i,2))

def result (m t : ℕ) := atLeast (fun x : Ballot m => (yes x).card) t
def middle (x : Ballot m) := univ.filter (fun i : Fin m => x (i,1))

theorem mem_yes (x : Ballot m) (i : Fin m) :
    i ∈ yes x ↔ x (i,0) = true ∧ x (i,1) = false ∨ x (i,2) = true := by
  simp [yes]

theorem accept_iff (x : Ballot m) : result m t x = true ↔ t ≤ (yes x).card := by
  rw [result,atLeast,decide_eq_true_eq]

theorem upper (t : ℕ) (hq : m < 2^q) :
    Phases (Seen (bits (Fin m × Fin 3))) (fun x (_ : Unit) => result m t x) (2^q) := by
  refine ⟨fun x => (middle x).card,fun x => lt_of_le_of_lt ?_ hq,?_⟩
  · simpa using card_le_univ (middle x)
  intro x y he
  have hh := seen_bits.mp he
  have h : middle x ⊆ middle y := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,Bool.le_iff_imp.mp (hh _) (mem_filter.mp hi).2⟩
  refine ⟨card_le_card h,fun hc _ => Bool.le_iff_imp.mpr ?_⟩
  intro hx
  apply (accept_iff y).mpr
  apply ((accept_iff x).mp hx).trans
  apply card_le_card
  intro i hi
  rw [mem_yes] at hi ⊢
  rcases hi with ⟨hi,ho⟩|hi
  · refine .inl ⟨Bool.le_iff_imp.mp (hh _) hi,Bool.eq_false_iff.mpr ?_⟩
    intro hn
    have h' : i ∈ middle x := by
      rw [eq_of_subset_of_card_le h hc.ge]
      exact mem_filter.mpr ⟨mem_univ _,hn⟩
    exact Bool.false_ne_true (ho.symm.trans (mem_filter.mp h').2)
  exact .inr (Bool.le_iff_imp.mp (hh _) hi)

def stage (m t n b : ℕ) : Ballot m := fun p =>
  if p.2 = 0 then decide (p.1.val < t ∨ p.1.val ≤ n)
  else if p.2 = 1 then decide (p.1.val < b)
  else decide (p.1.val < n ∧ p.1.val < t - 1)

theorem stage_mono {n n' b b' : ℕ} (hn : n ≤ n') (hb : b ≤ b') :
    stage m t n b ≤ stage m t n' b' := by
  intro p
  apply Bool.le_iff_imp.mpr
  unfold stage
  split_ifs <;> simp only [decide_eq_true_eq] <;> omega

theorem stage_yes (i : Fin m) (n b : ℕ) : i ∈ yes (stage m t n b) ↔
    ((i.val < t ∨ i.val ≤ n) ∧ b ≤ i.val) ∨ (i.val < n ∧ i.val < t - 1) := by
  rw [mem_yes]
  simp [stage]

end

end Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
