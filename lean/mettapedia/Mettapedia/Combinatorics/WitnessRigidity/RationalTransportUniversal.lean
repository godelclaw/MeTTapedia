import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportTests
import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportCategorical

/-!
# The unique least complete set of tests, for all real pricing rules
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
open JointTest TreeTransport UniformTransport

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {u : I × X × Y → ℝ} {w : X ⊕ Y → ℝ}
variable {p : X → ℝ} {q : Y → ℝ}
variable [Nonempty I]

theorem complete_iff (T : (X → ℝ) → (Y → ℝ) → Prop) : Complete I T ↔
    ∀ p q, Law p → Law q → Pinned I p q → T p q := by
  constructor
  · intro ht p q hp hq h
    obtain ⟨f,hf⟩ := single_out hp hq h
    obtain ⟨r,s,hr,hs,hk,hl⟩ := ht 0 (tariffs f) p q hp hq
    obtain ⟨rfl,rfl⟩ := (hf r s hr hs).mp hl
    exact hk
  intro ht c d p q hp hq
  obtain ⟨r,s,hr,hs,_,_,hk,_,hl⟩ := improve hp hq c d
  exact ⟨r,s,hr,hs,ht _ _ hr hs hk,hl⟩

theorem pinned_size (hp : Law p) (hq : Law q) (h : Pinned I p q) :
    Empirical (ceiling I (X ⊕ Y)) p q :=
  (complete_iff _).mp finite_test p q hp hq h

theorem categorical_iff (T : (X → ℝ) → (Y → ℝ) → Prop) : Complete I T ↔
    ∀ (f : I → X ⊕ Y → X ⊕ Y) p q, Law p → Law q → AgreesOn f p q →
      ∃ r s, Law r ∧ Law s ∧ T r s ∧ AgreesOn f r s := by
  constructor
  · intro ht f p q hp hq he
    obtain ⟨r,s,hr,hs,hk,hl⟩ := ht 0 (tariffs f) p q hp hq
    rw [exact_zero hp hq he,categorical hr hs] at hl
    exact ⟨r,s,hr,hs,hk,hl⟩
  intro ht
  apply (complete_iff T).mpr
  rintro p q hp hq ⟨f,he,hu⟩
  obtain ⟨r,s,hr,hs,hk,hl⟩ := ht f p q hp hq he
  obtain ⟨rfl,rfl⟩ := hu r s hr hs hl
  exact hk

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
