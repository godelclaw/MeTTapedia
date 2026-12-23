import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthBound
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# How many comparisons can a bounded history support?
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
variable {A : Type}

def Adequate (d : ℕ) (tag : Game → A) :=
  ∀ f g, Within d f → Within d g → tag f = tag g → f ≤ g

def leaf : Game → Fin 3
  | .done a => a
  | _ => 0

def refineTag (tag : Game → A) : Game → (Fin 3 ⊕ Bool × Set A)
  | .done x => .inl x
  | .choose _ f => .inr (true,Set.range (tag ∘ f))
  | .reveal _ f => .inr (false,Set.range (tag ∘ f))

theorem leaf_ok : Adequate 0 leaf := by
  intro f g hf hg he
  cases f <;> cases g <;> try contradiction
  simp [leaf] at he
  rw [he]

theorem refine_ok {tag : Game → A} (h : Adequate d tag) : Adequate (d+1) (refineTag tag) := by
  intro f g hf hg he
  cases f <;> cases g <;> simp only [refineTag,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
    true_and,reduceCtorEq,false_and] at he
  · rw [he]
  · rename_i I a f J b g
    apply choose_le.mpr
    intro i
    have hh : tag (f i) ∈ Set.range (tag ∘ g) := he ▸ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hh
    exact (h _ _ (hf.2 i) (hg.2 j) hj.symm).trans (choose_le.mp (le_refl _) j)
  rename_i I a f J b g
  apply le_reveal.mpr
  intro j
  have hh : tag (g j) ∈ Set.range (tag ∘ f) := he.symm ▸ ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := hh
  exact (le_reveal.mp (le_refl (reveal a f)) i).trans (h _ _ (hf.2 i) (hg.2 j) hi)

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
