import Mettapedia.Combinatorics.WitnessRigidity.InterleavingCut
import Mathlib.Order.Basic

/-!
# One comparison tests every possible partner
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable {g : Tree X} {h : Tree Y} {k : Tree Z}
variable {R : X → Y → Prop} {S : Y → Z → Prop} {T : X → Z → Prop}
/-- Every public test involving the old game can be met by the new game
up to a related terminal outcome. Testing the old dual with equality suffices. -/
theorem contexts : Compares R g h ↔
    ∀ (Z : Type u) (k : Tree Z) (P : Z → X → Prop),
      Joint P k g → Joint (fun z y => ∃ x, P z x ∧ R x y) k h := by
  constructor
  · intro p Z k P t
    exact t.cut p (fun _ x _ hx hy => ⟨x,hx,hy⟩)
  intro hq
  have hh := hq X g.dual Eq (copy g)
  exact hh.mono (fun x y ⟨_,e,he⟩ => e.symm ▸ he)

namespace Tree

instance : Preorder (Tree X) where
  le a b := Compares Eq a b
  le_refl := copy
  le_trans _ _ _ a b := Compares.trans a b (fun _ _ _ => Eq.trans)

variable {f : Tree X}

theorem order : g ≤ f ↔ ∀ (Z : Type u) (k : Tree Z) (P : Z → X → Prop),
    Joint P k g → Joint P k f := by
  change Compares Eq g f ↔ _
  simp only [contexts,exists_eq_right]

theorem replace (p : Joint R g h) (e : g ≤ f) : Joint R f h :=
  (p.swap.cut (show Compares Eq g f from e) (T := fun y x => R x y)
    (fun _ _ _ hp he => he ▸ hp)).swap

theorem dual_le : g.dual ≤ f.dual ↔ f ≤ g := by
  change Joint Eq g.dual.dual f.dual ↔ Joint Eq f.dual g
  rw [dual_dual]
  exact ⟨fun p => p.swap.mono (fun _ _ => Eq.symm),
    fun p => p.swap.mono (fun _ _ => Eq.symm)⟩

end Tree

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
