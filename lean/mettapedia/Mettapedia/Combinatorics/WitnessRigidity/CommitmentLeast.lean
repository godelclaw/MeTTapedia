import Mettapedia.Combinatorics.WitnessRigidity.CommitmentTests
import Mettapedia.Combinatorics.WitnessRigidity.CommitmentTwo

/-!
# The unique least suite when both spaces and the observer set have at least two elements
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {p : X → ℝ} {q : Y → ℝ} {f : I → X ⊕ Y → X ⊕ Y}
variable [Nontrivial I] [Nontrivial X] [Nontrivial Y]

theorem two_points (X : Type*) [Nontrivial X] : ∃ s : Finset X, s.card = 2 := by
  obtain ⟨x,y,h⟩ := exists_pair_ne X
  exact ⟨{x,y},by simp [h]⟩

theorem exists_essential : HasTest (Essential (X := X) (Y := Y) I) := by
  obtain ⟨s,hs⟩ := two_points X
  obtain ⟨t,ht⟩ := two_points Y
  have hn := card_pos.mp (hs.symm ▸ (by decide : 0 < 2) : 0 < s.card)
  refine ⟨_,_,uniform_law hn,uniform_law (card_pos.mp (by omega : 0 < t.card)),
    uniform_pinned hn (hs.trans ht.symm),?_⟩
  intro h
  have := pure_card h
  omega

theorem least (T : (X → ℝ) → (Y → ℝ) → Prop) : Tests I T ↔
    ∀ p q, Law p → Law q → Essential I p q → T p q := by
  rw [tests_iff]
  refine and_iff_right_of_imp ?_
  intro h
  obtain ⟨x,y,hx,hy,he⟩ := exists_essential (X := X) (Y := Y) (I := I)
  exact ⟨x,y,hx,hy,h x y hx hy he⟩

theorem restricted (T : (X → ℝ) → (Y → ℝ) → Prop) : Tests I T ↔ Meets I T :=
  ⟨tested,fun h => (least T).mpr (fun _ _ hp hq => necessary h hp hq)⟩

theorem two_tests (T : (X → ℝ) → (Y → ℝ) → Prop) : Tests (Fin 2) T ↔
    ∀ s : Finset X, ∀ t : Finset Y, 2 ≤ s.card → s.card = t.card → T (uniform s) (uniform t) := by
  rw [least]
  constructor
  · intro h s t hs he
    have hp := uniform_law (s := s) (card_pos.mp (by omega))
    have hq := uniform_law (s := t) (card_pos.mp (by omega))
    exact h _ _ hp hq ((essential_two hp hq).mpr ⟨s,t,hs,he,rfl,rfl⟩)
  intro h p q hp hq hk
  obtain ⟨s,t,hs,he,rfl,rfl⟩ := (essential_two hp hq).mp hk
  exact h s t hs he

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
