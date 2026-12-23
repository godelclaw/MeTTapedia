import Mettapedia.Combinatorics.WitnessRigidity.InterleavingLevels

/-!
# Independent comparison of the two indices
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
namespace Three
open Tree
variable {a b c : Fin 3} {i j k : ℕ}
theorem third : ∀ a b : Fin 3, a ≠ b →
    (b ≠ next a ∨ b ≠ prev a) := by decide

theorem along_step (h : Across k) (hs : Across (k+1)) : Along (k+1) := by
  intro a b i j hab he
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [show level (k+1) a = either (.done a)
      (both (level k (next a)) (level k (prev a))) by rfl,split] at he
    rcases he with (he|he)|(he|he)
    · exact level_bound hs he
    · exact False.elim (different_levels (i := j) (j := k+1) hab.symm he)
    · exact False.elim (inside hab he)
    obtain ⟨hl,hr⟩ := le_both.mp he
    rcases third a b hab with h₁|h₂
    · exact (h a b _ _ _ hab (different a).1.symm h₁ hl).le.trans (Nat.le_succ k)
    exact (h a b _ _ _ hab (different a).2.1.symm h₂ hr).le.trans (Nat.le_succ k)

theorem index (k : ℕ) : Across k ∧ Along k := by
  induction k with
  | zero =>
    constructor
    · intro a b c i j _ ha hb he
      exact False.elim (outside ha hb he)
    intro a b i j hab he
    cases i
    · exact Nat.zero_le _
    exact False.elim (inside hab he)
  | succ k ih => exact ⟨across_step ih.2,along_step ih.1 (across_step ih.2)⟩

theorem compare_indices {m n : ℕ} (h : a ≠ b)
    (ht : both (level i a) (level j b) ≤ both (level m a) (level n b)) :
    i ≤ m ∧ j ≤ n := by
  obtain ⟨he,hf⟩ := le_both.mp ht
  have hh : both (level j b) (level i a) ≤ both (level i a) (level j b) := by
    have hu := le_both.mp (le_refl (both (level j b) (level i a)))
    exact le_both.mpr ⟨hu.2,hu.1⟩
  exact ⟨(index m).2 a b i j h he,(index n).2 b a j i h.symm (hh.trans hf)⟩

end Three

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
