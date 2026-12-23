import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthFamily

/-!
# Six games with a common local meaning
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
theorem levels_grow (k : ℕ) (c : Fin 3) : level k c ≤ level (k+1) c := by
  induction k generalizing c with
  | zero => exact (either_le.mp (le_refl (level 1 c))).1
  | succ k ih =>
    obtain ⟨hl,hr⟩ := either_le.mp (le_refl (level (k+1+1) c))
    apply either_le.mpr
    refine ⟨hl,le_trans ?_ hr⟩
    obtain ⟨h₁,h₂⟩ := le_both.mp (le_refl (both (level k (next c)) (level k (prev c))))
    exact le_both.mpr ⟨h₁.trans (ih _),h₂.trans (ih _)⟩

theorem levels_le (h : m ≤ n) (c : Fin 3) : level m c ≤ level n c := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (levels_grow ..)

theorem level_depth (m : ℕ) (c : Fin 3) : Within (2*m) (level m c) := by
  induction m generalizing c with
  | zero => trivial
  | succ m ih =>
    rw [Nat.mul_succ]
    exact bound_either (by trivial) (bound_both (ih _) (ih _))

def label (i : Letter 3) : Fin 6 :=
  ⟨2 * i.1.val + i.2.toNat,by cases h : i.2 <;> simp <;> omega⟩

theorem unique_label : Function.Injective label := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hh := congrArg Fin.val h
  cases b <;> cases c <;> simp [label] at hh ⊢ <;> omega

theorem base_depth (i : Fin 6) : Within 13 (piece i) :=
  bound_both (later (level_depth _ _) (by omega)) (later (level_depth _ _) (by omega))

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
