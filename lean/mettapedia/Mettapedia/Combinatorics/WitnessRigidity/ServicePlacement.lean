import Mettapedia.Combinatorics.WitnessRigidity.ServiceCorner

/-!
# Editing one factor per column along a single line or around a pivot
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {Z : Type*} {n : ℕ} {a b : Fin n → Z} {k : ℚ} {w : Z → ℚ}
variable {A B : Z → Z → Prop} {E : Fin n → Finset Z}

def lineAt (y : Fin n → Z) (i : Fin n) (L : Finset Z) : Policy n Z :=
  fun t => if t ∈ L.image (Function.update y i) then some i else none

def bend (y : Fin n → Z) (i j : Fin n) (v : Z) : Policy n Z :=
  fun t => if t = y then some j else if t = Function.update y i v then some i else none

def Localized (σ : Policy n Z) :=
  (∃ y i L, σ = lineAt y i L) ∨ (∃ y i j v, i ≠ j ∧ σ = bend y i j v)

theorem product_pos (hw : ∀ z, 0 ≤ w z) (ha : 0 < weight n w a) (i : Fin n) :
    0 < w (a i) :=
  lt_of_le_of_ne (hw _) (Ne.symm (prod_ne_zero_iff.mp ha.ne' i (mem_univ _)))

theorem line_step {σ : Policy n Z} (hw : ∀ z, 0 ≤ w z) (hw₀ : ∀ z, 0 < w z → A z z)
    (y : Fin n → Z) (i : Fin n) {u v t : Z}
    (hy : 0 < atSite w y i t) (h : A u v ∨ σ (Function.update y i v) = some i ∧ B u v) :
    stepAt A B σ (Function.update y i u) (Function.update y i v) := by
  intro l
  by_cases he : l = i
  · subst l
    simpa using h
  left
  have hp := product_pos (a := Function.update y i t) hw hy l
  simpa [he] using hw₀ _ hp

theorem line_path (hw : ∀ z, 0 ≤ w z) (hw₀ : ∀ z, 0 < w z → A z z)
    {y : Fin n → Z} {i : Fin n} {u v : Z} {L : Finset Z}
    (hy : 0 < atSite w y i u) (hp : pathOn A B L u v) :
    Relation.ReflTransGen (stepAt A B (lineAt y i L))
      (Function.update y i u) (Function.update y i v) := by
  induction hp with
  | refl => exact .refl
  | tail _ ht ih =>
    refine .tail ih (line_step hw hw₀ y i hy (ht.imp_right fun h => ⟨?_,h.2⟩))
    simp [lineAt,mem_image_of_mem (Function.update y i) h.1]

theorem bend_path (hw : ∀ z, 0 ≤ w z) (hw₀ : ∀ z, 0 < w z → A z z)
    {y : Fin n → Z} {i j : Fin n} {u v : Z}
    (hy : 0 < weight n w y) (hu : B u (y j)) (hv : B (y i) v) (hne : v ≠ y i) :
    Relation.ReflTransGen (stepAt A B (bend y i j v))
      (Function.update y j u) (Function.update y i v) := by
  let σ := bend y i j v
  have hh : Function.update y i v ≠ y :=
    fun h => hne (by simpa using congrFun h i)
  have he : σ (Function.update y i v) = some i := by simp [σ,bend,hh]
  have h₁ := line_step (σ := σ) hw hw₀ y j
    (hy.trans_eq (atSite_self _ _ _).symm) (Or.inr ⟨by simp [σ,bend],hu⟩)
  have h₂ := line_step (σ := σ) hw hw₀ y i
    (hy.trans_eq (atSite_self _ _ _).symm) (Or.inr ⟨he,hv⟩)
  simp only [Function.update_eq_self] at h₁ h₂
  exact .tail (.single h₁) h₂

variable [Fintype Z]

theorem line_cost (y : Fin n → Z) (i : Fin n) (L : Finset Z) :
    (edits (lineAt y i L)).card ≤ L.card := by
  apply le_trans _ (card_image_le (s := L) (f := Function.update y i))
  apply card_le_card
  intro x hx
  simpa [edits,lineAt] using hx

theorem bend_cost (y : Fin n → Z) (i j : Fin n) (v : Z) :
    (edits (bend y i j v)).card ≤ 2 := by
  have hs : edits (bend y i j v) ⊆ {y,Function.update y i v} := by
    intro x hx
    by_cases h : x = y
    · simp [h]
    simpa [bend,h] using (mem_filter.mp hx).2
  exact (card_le_card hs).trans (by simpa using card_insert_le y {Function.update y i v})

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
