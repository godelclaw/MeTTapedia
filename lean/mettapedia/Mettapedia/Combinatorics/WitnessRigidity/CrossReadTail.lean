import Mettapedia.Combinatorics.WitnessRigidity.CrossReadFresh

/-!
# Exponential loss for adaptive families of skipped stars
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

variable {x y z : Bits I} {L : Reader I A} {R : Reader I B} {a : A} {b : B}
    {E : A → B → Prop} {edge : I → I → Prop} {i j k : I}
variable {p : Bits I → A} {s : Bits I → B} {w : Bits I → ℝ}
variable [Fintype I] [Fintype A] [Fintype B] {C : ℝ}
variable {J : Type*} [Fintype J] {u v c : Bits I → J → I} {m : Bits I → ℝ} {q t : ℝ}

omit [Fintype I] in
theorem counts (u v : J → I) (y : Bits I) (q : ℝ) :
    q ^ count u v y = ∏ j, trial (u j) (v j) q y := by
  rw [count,← prod_const]
  rw [prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases h : Hits u v y j
  · simp [trial,h.1,h.2,Hits]
  · have hn : ¬ (y (u j) = true ∧ y (v j) = true) := h
    simp only [trial,hn,h,ite_false]

theorem Slice.tail {r : ℕ}
    (h : Slice edge L R E p s w) (hc : Costed p s w C)
    (hs : ∀ x, w x ≠ 0 → Function.Injective (c x) ∧
      ∀ j, SkippedStar edge L R (p x) (s x) (u x j) (v x j) (c x j))
    (hr : ∀ x, w x ≠ 0 → (Overlaps L R (p x) (s x)).card ≤ r)
    (hm : Distribution m) (hw : ∀ x, w x ≤ m x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hq : 0 < q) (hl : q ≤ 1)
    (hi : ∀ x, w x ≠ 0 → Pairs (u x) (v x) ∧
      ∀ j, Fresh m (u x j) t ∧ Fresh m (v x j) t) :
    (∑ x, w x)^3 * q ^ r ≤ C ^ 2 * (1 - (1 - q) * t * t) ^ Fintype.card J := by
  have hn : 0 ≤ 1 - (1 - q) * t * t := by
    have hh := mul_le_mul_of_nonneg_right (show 1 - q ≤ 1 by linarith) ht
    have hh' := mul_le_mul_of_nonneg_right hh ht
    nlinarith
  apply h.stars hc hs hr hq hl hw (pow_nonneg hn _)
  intro x hx
  simp_rw [counts]
  exact ((hi x hx).1.moment hm (hi x hx).2 q univ).trans_le (by rw [card_univ])

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
