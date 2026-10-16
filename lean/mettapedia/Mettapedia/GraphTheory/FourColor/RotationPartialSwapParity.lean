import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemKauffmanParity
import Mettapedia.GraphTheory.Kempe.PairHistory

/-! # Spherical formation parity under a proper partial transposition

Two proper source colourings that differ pointwise by one fixed nonzero
colour transposition are joined by actual switches of that pair. Each
intermediate colouring remains Tait, so spherical formation parity applies
throughout. The statement concerns complete source fields.
-/

namespace Mettapedia.GraphTheory.FourColor.RotationPartialSwapParity

open _root_.SimpleGraph GoertzelV24KauffmanParity GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceTwoSided

noncomputable section

theorem sum_partialSwap {X Y A : Type*} [DecidableEq A]
    (c d : X → A) (r s : Y → A) (a b : A)
    (left : ∀ x, d x = c x ∨ d x = Equiv.swap a b (c x))
    (right : ∀ y, s y = r y ∨ s y = Equiv.swap a b (r y)) :
    ∀ z : X ⊕ Y, Sum.elim d s z = Sum.elim c r z ∨
      Sum.elim d s z = Equiv.swap a b (Sum.elim c r z) := by
  rintro (x | y)
  · exact left x
  · exact right y

/-- Surjective observations transport a pointwise partial transposition
without expanding the construction of either colouring. -/
theorem partialSwap_of_readings {X Y A : Type*} [DecidableEq A]
    (observe : X → Y) (onto : Function.Surjective observe)
    (C D : Y → A) (c d : X → A) (a b : A)
    (readC : ∀ x, C (observe x) = c x) (readD : ∀ x, D (observe x) = d x)
    (partialSwap : ∀ x, d x = c x ∨ d x = Equiv.swap a b (c x)) :
    ∀ y, D y = C y ∨ D y = Equiv.swap a b (C y) := by
  intro y
  obtain ⟨x,rfl⟩ := onto y
  rw [readC,readD]
  exact partialSwap x

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E) (injective : Function.Injective RS.endpoints)
  (sphere : BridgelessSphericalCubicMapData RS) (twoSided : OrbitFacesTwoSided RS)
  {a b : Color} (pair : ValidColorPair a b)

include injective sphere twoSided pair in
theorem history (C D : RS.EdgeColoring Color) (proper : RS.IsTaitEdgeColoring C)
    (moves : Relation.ReflTransGen (KempePairHistory.Step a b) C D) :
    RS.IsTaitEdgeColoring D ∧ formationParity D a b (a+b) = formationParity C a b (a+b) := by
  induction moves with
  | refl => exact ⟨proper,rfl⟩
  | @tail D F _ step ih =>
    obtain ⟨K,rfl⟩ := step
    refine ⟨?_,?_⟩
    · intro e
      by_cases selected : e ∈ D.kempeComponentSet a b K
      · rw [D.swapOnKempeComponent_apply_of_mem selected]
        rcases D.mem_bicoloredSet_of_mem_kempeComponentSet selected with h | h
        · simpa [h] using pair.2.1
        · simpa [h] using pair.1
      · rw [D.swapOnKempeComponent_apply_of_not_mem selected]
        exact ih.1 e
    · exact (GoertzelV24RotationSystemKauffmanParity.formationParity_swapOnKempeComponent_spherical
        RS injective sphere twoSided D ih.1 pair K).trans ih.2

include injective sphere twoSided pair in
theorem pointwise (C D : RS.EdgeColoring Color) (proper : RS.IsTaitEdgeColoring C)
    (partialSwap : ∀ e, D e = C e ∨ D e = Equiv.swap a b (C e)) :
    formationParity D a b (a+b) = formationParity C a b (a+b) :=
  (history RS injective sphere twoSided pair C D proper
    (KempePairHistory.of_pointwise C D a b partialSwap)).2

end
end Mettapedia.GraphTheory.FourColor.RotationPartialSwapParity
