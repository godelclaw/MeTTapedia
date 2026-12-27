import MettapediaFourColor.LocalPortSpreadPick

/-!
# Subdivide each edge between equal signs to make a bipartite graph
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Sheets
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {x y z : V}

abbrev Regular (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∀ i, (G.neighborFinset i).card = 3

abbrev Place (V : Type) := V ⊕ Sym2 V

def slot (p : V → F2) (x y : V) : Place V :=
  if p x = p y then .inr s(x,y) else .inl y

def offers (G : SimpleGraph V) (p : V → F2) : Place V → Place V → Prop
  | .inl i, .inl j => G.Adj i j ∧ p i = 0 ∧ p j ≠ 0
  | .inl i, .inr e => p i = 0 ∧ ∃ j, G.Adj i j ∧ p i = p j ∧ s(i,j) = e
  | .inr e, .inl i => p i ≠ 0 ∧ ∃ j, G.Adj i j ∧ p i = p j ∧ s(i,j) = e
  | .inr _, .inr _ => False

omit [Fintype V] [DecidableEq V] in
theorem slot_inj (p : V → F2) (x : V) : Function.Injective (slot p x) := by
  intro i j h
  unfold slot at h
  split_ifs at h <;> simp at h <;> grind

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem slot_iff (x : V) (v : Place V) :
    (offers G p (.inl x) v ↔ p x = 0 ∧ ∃ y, G.Adj x y ∧ slot p x y = v) ∧
    (offers G p v (.inl x) ↔ p x ≠ 0 ∧ ∃ y, G.Adj x y ∧ slot p x y = v) := by
  cases v with
  | inl i =>
    have k := (show ∀ x y : F2, x ≠ 0 → (y = 0 ↔ x ≠ y) by decide +kernel) (p x) (p i)
    have t : (∃ y, G.Adj x y ∧ slot p x y = .inl i) ↔ G.Adj x i ∧ p x ≠ p i := by
      constructor
      · rintro ⟨j,e,h⟩
        unfold slot at h
        split at h
        · contradiction
        next n => exact (Sum.inl.inj h : j=i) ▸ And.intro e n
      rintro ⟨e,h⟩
      exact ⟨i,e,by simp [slot,h]⟩
    rw [t,offers,offers,G.adj_comm i x]
    by_cases h : p x = 0
    · simp [h,eq_comm]
    simp [h,k h,and_comm]
  | inr e =>
    have t : (∃ y, G.Adj x y ∧ slot p x y = .inr e) ↔
        ∃ y, G.Adj x y ∧ p x = p y ∧ s(x,y) = e := by
      apply exists_congr
      intro i
      unfold slot
      split_ifs with h <;> simp [h]
    rw [t,offers,offers]
    exact ⟨Iff.rfl,Iff.rfl⟩

end Sheets

end
end FourColor.Augment.Local.Port.Height
