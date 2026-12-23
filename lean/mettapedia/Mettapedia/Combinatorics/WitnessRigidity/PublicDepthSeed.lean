import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthBase
import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthExpand

/-!
# A starting family for iteration
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
theorem below_piece {i : Fin 6} (h : m ≤ i.val+1) (k : n ≤ 6-i.val-1+1) :
    both (level m 0) (level n 1) ≤ piece i := by
  obtain ⟨hl,hr⟩ := le_both.mp (le_refl (both (level m 0) (level n 1)))
  exact le_both.mpr ⟨hl.trans (levels_le h _),hr.trans (levels_le k _)⟩

theorem excluded {i : Fin 6} (h : i.val+1 < m ∨ 6-i.val-1+1 < n) :
    ¬both (level m 0) (level n 1) ≤ piece i := by
  intro he
  unfold piece at he
  have hh := compare_indices (by decide : (0 : Fin 3) ≠ 1) he
  omega

def seed : Family 3 13 where
  play i := piece (label i)
  bound i := base_depth _
  localTest _ _ := score _ _
  above i := by
    let s := {j : Fin 6 | j ≠ label i}
    obtain ⟨j,hj⟩ := Classical.choice (another i)
    have hs : s.Nonempty := ⟨label j,fun h => hj (unique_label h)⟩
    refine ⟨menu s hs,fun h => (membership s hs _).mp h rfl,?_⟩
    intro t ht
    exact (membership s hs _).mpr (fun he => ht (unique_label he))
  below i := by
    by_cases h : (label i).val < 4
    · refine ⟨both (level 5 0) (level 1 1),excluded (by omega),2,?_⟩
      intro b
      cases b <;> apply below_piece <;> decide
    refine ⟨both (level 1 0) (level 5 1),excluded (by omega),0,?_⟩
    intro b
    cases b <;> apply below_piece <;> decide

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
