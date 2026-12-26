import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankPolynomial

/-!
# Changing the degree allowance

Higher individual degree in the factors never improves the width for
a polynomial in a fixed box. Extra coefficients may be dropped. In
the other direction the layers may be padded by zero matrices.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
open Matrix Finset
open scoped Classical
open MvPolynomial

variable {K : Type*} [CommRing K] {n D D' w : ℕ}

noncomputable def pad (h : D ≤ D') (M : Layers (Powers D) K n w) : Layers (Powers D') K n w :=
  fun i => Function.extend (Fin.castLEEmb (Nat.succ_le_succ h)) (M i) (fun _ => 0)

theorem product_pad (h : D ≤ D') (M : Layers (Powers D) K n w) :
    polyProduct (pad h M) = polyProduct M := by
  let e := Fin.castLEEmb (Nat.succ_le_succ h)
  have eq (i : Fin n) :
      ∑ a : Powers D, (X i : MvPolynomial (Fin n) K)^a.val • (M i a).map (C : K →+* MvPolynomial (Fin n) K) =
        ∑ b : Powers D', (X i : MvPolynomial (Fin n) K)^b.val • (pad h M i b).map (C : K →+* MvPolynomial (Fin n) K) := by
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro b out
      have zero : pad h M i b = 0 := Function.extend_apply' _ _ _ out
      simp [zero]
    · intro a
      have same : pad h M i (e a) = M i a := e.injective.extend_apply _ _ _
      rw [same]
      rfl
  unfold polyProduct weighted
  rw [← funext eq]

theorem ProductForm.change {f : MvPolynomial (Fin n) K}
    (h : ProductForm D' f w) (small : InBox D f) : ProductForm D f w := by
  rcases le_total D D' with le | le
  · exact h.truncate small le
  obtain ⟨M,i,j,ok⟩ := h
  exact ⟨pad le M,i,j,by rw [product_pad,ok]⟩

def AnyDegree (f : MvPolynomial (Fin n) K) (w : ℕ) := ∃ D, ProductForm D f w

theorem any_iff {f : MvPolynomial (Fin n) K} (small : InBox D f) :
    AnyDegree f w ↔ Realizes (table D f) w := by
  constructor
  · rintro ⟨d,h⟩
    exact ((product_iff _ _).mp (h.change small)).2
  · exact fun h => ⟨D,(product_iff _ _).mpr ⟨small,h⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
