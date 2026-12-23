import Mettapedia.Combinatorics.WitnessRigidity.InterleavingColors

/-!
# The number of rounds survives comparison
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
namespace Three
open Tree
variable {a b c : Fin 3} {i j k : ℕ}
def Across (k : ℕ) :=
  ∀ a b c i j, a ≠ b → a ≠ c → b ≠ c →
    both (level i a) (level j b) ≤ level k c → i < k

def Along (k : ℕ) :=
  ∀ a b i j, a ≠ b → both (level i a) (level j b) ≤ level k a → i ≤ k

theorem outside (ha : a ≠ c) (hb : b ≠ c) :
    ¬both (level i a) (level j b) ≤ .done c := by
  intro h
  have he := accepts (p := fun x => x ≠ c) h (both_win.mpr
    ⟨own (p := fun x => x ≠ c) ha i,own (p := fun x => x ≠ c) hb j⟩)
  exact he rfl

theorem inside (h : a ≠ b) :
    ¬both (level (i+1) a) (level j b) ≤ .done a := by
  intro he
  have hh := accepts (p := fun x => x ≠ a) he (both_win.mpr
    ⟨two a a i,own (p := fun x => x ≠ a) h.symm j⟩)
  exact hh rfl

theorem across_step (h : Along k) : Across (k+1) := by
  intro a b c i j hab hac hbc he
  rw [level,split] at he
  have hh := he.resolve_left (by
    change ¬ (level i a ≤ level (k+1) c ∨ level j b ≤ level (k+1) c)
    exact not_or.mpr ⟨different_levels hac,different_levels hbc⟩)
  have hz := le_both.mp (hh.resolve_left (outside hac hbc))
  rw [Nat.lt_succ_iff]
  rcases order a b c hab hac hbc with ho | ho
  · exact h a b i j hab (ho.1 ▸ hz.1)
  exact h a b i j hab (ho.2 ▸ hz.2)

theorem level_bound (hk : Across k) (he : level i a ≤ level k a) : i ≤ k := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    have hh := (either_le.mp he).2
    exact hk _ _ _ _ _ (different a).2.2 (different a).1 (different a).2.1 hh

end Three

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
