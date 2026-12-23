import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthWords

/-!
# One move suffices to pass from m plus one pairs to two to the m pairs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
namespace Family

variable (a : Family (m+1) d)

def rest (a : Family (m+1) d) (i : Letter (2^m)) : Game :=
  reveal (another i) (fun j => a.block (word j.val))

theorem escapes (i : Letter (2^m)) : ¬ a.rest i ≤ a.block (word i) := by
  intro he
  rcases whitman.mp he with ⟨j,hj⟩|⟨t,ht⟩
  · exact j.property (word_unique (a.block_le hj))
  obtain ⟨l,hx,k,hk⟩ := a.below (t,word i t)
  apply hx
  refine le_trans ?_ ht
  apply le_reveal.mpr
  intro j
  have hh : a.play (k,word j.val k) ≤ a.block (word j.val) :=
    choose_le.mp (le_refl (a.block (word j.val))) k
  exact (hk _).trans hh

def expand (a : Family (m+1) d) (hm : 0 < m) : Family (2^m) (d+1) where
  play i := (a.block (word i)).dual
  bound _ := reverse ⟨inferInstance,fun _ => a.bound _⟩
  localTest i p := by
    rw [dual_force,← majority_dual]
    apply not_congr
    change (∃ j, (a.play (j,word i j)).guarantees _) ↔ _
    simp [a.localTest]
  above i := by
    refine ⟨(a.rest i).dual,fun h => a.escapes i (dual_le.mp h),?_⟩
    intro j hj
    exact dual_le.mpr (le_reveal.mp (le_refl (a.rest i)) ⟨j,hj⟩)
  below i := by
    obtain ⟨j,t,ht⟩ := avoiding hm i
    obtain ⟨u,hn,hu⟩ := a.block_above t (word i t)
    exact ⟨u.dual,fun he => hn _ rfl (dual_le.mp he),j,fun b => dual_le.mpr (hu _ (ht b))⟩

end Family

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
