import Mettapedia.Combinatorics.WitnessRigidity.InterleavingMinimum

/-!
# Comparison rules for joins and meets, including Whitman's condition
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u
namespace Tree
variable {X : Type*} {f g h : Tree X} {I : Type*}

theorem choose_le {X : Type u} {I : Type u} {a : Nonempty I} {w : I → Tree X} {h : Tree X} :
    choose a w ≤ h ↔ ∀ i, w i ≤ h := by
  change Joint Eq (choose a w).dual h ↔ _
  rw [dual]
  exact ⟨fun p i => p.select i,fun p => .seeLeft p⟩

theorem le_reveal {X : Type u} {I : Type u} {a : Nonempty I} {w : I → Tree X} {h : Tree X} :
    h ≤ reveal a w ↔ ∀ i, h ≤ w i := by
  change Joint Eq h.dual (reveal a w) ↔ _
  exact ⟨fun p i => (p.swap.select i).swap,fun p => .seeRight p⟩

theorem whitman {X : Type u} {I J : Type u} {a : Nonempty I} {b : Nonempty J}
    {f : I → Tree X} {g : J → Tree X} :
    reveal a f ≤ choose b g ↔ (∃ i, f i ≤ choose b g) ∨ ∃ j, reveal a f ≤ g j := by
  change Joint Eq (reveal a f).dual (choose b g) ↔ _
  rw [dual]
  constructor
  · intro p
    cases p with
    | left i h => exact .inl ⟨i,h⟩
    | right j h => exact .inr ⟨j,h⟩
  rintro (⟨i,hi⟩|⟨j,hj⟩)
  · exact .left i hi
  exact .right j hj

theorem accepts {p : X → Prop} (ht : f ≤ g) (hf : f.guarantees p) :
    g.guarantees p := respects ht hf
end Tree

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
