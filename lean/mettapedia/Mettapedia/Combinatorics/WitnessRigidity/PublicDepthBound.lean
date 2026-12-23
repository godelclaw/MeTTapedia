import Mettapedia.Combinatorics.WitnessRigidity.InterleavingSize

/-!
# Counting public moves, including both choice and revelation
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
abbrev Game := Tree (Fin 3)
variable {m n d : ℕ} {f g : Game}
/-- Every path has at most this many moves and every branching set is finite. -/
def Within : ℕ → Game → Prop
  | _, .done _ => True
  | 0, .choose _ _ => False
  | 0, .reveal _ _ => False
  | k+1, .choose (I := I) _ h => Finite I ∧ ∀ i, Within k (h i)
  | k+1, .reveal (I := I) _ h => Finite I ∧ ∀ i, Within k (h i)

theorem later (hf : Within m f) (h : m ≤ n) : Within n f := by
  induction f generalizing m n with
  | done _ => simp [Within]
  | choose a _ ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      cases n with
      | zero => omega
      | succ n => exact ⟨hf.1,fun i => ih i (m := m) (hf.2 i) (by omega)⟩
  | reveal a _ ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      cases n with
      | zero => omega
      | succ n => exact ⟨hf.1,fun i => ih i (m := m) (hf.2 i) (by omega)⟩

theorem reverse (h : Within d f) : Within d f.dual := by
  induction f generalizing d with
  | done x => simp [dual,Within]
  | choose a _ ih =>
    cases d with
    | zero => contradiction
    | succ d => exact ⟨h.1,fun i => ih i (h.2 i)⟩
  | reveal a _ ih =>
    cases d with
    | zero => contradiction
    | succ d => exact ⟨h.1,fun i => ih i (h.2 i)⟩

theorem bound_both (hf : Within d f) (hg : Within d g) : Within (d+1) (both f g) := by
  refine ⟨inferInstance,?_⟩
  intro b
  cases b
  · exact hg
  exact hf

theorem bound_either (hf : Within d f) (hg : Within d g) : Within (d+1) (either f g) := by
  refine ⟨inferInstance,?_⟩
  intro b
  cases b
  · exact hg
  exact hf

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
