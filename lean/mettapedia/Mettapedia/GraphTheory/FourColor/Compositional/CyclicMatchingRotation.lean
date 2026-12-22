import Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching

/-!
# Noncrossing matchings under rotation of the boundary circle

Cyclic boundary coordinates on a finite cut are pinned by the facial
successor only up to rotation.  This file shows the pin is enough: any two
coordinate systems with the same successor differ by a rotation, and
noncrossing of a matching is invariant under conjugating by a rotation.
Measuring positions from one chord endpoint makes the criterion independent
of the choice of origin, at every positive boundary width.
-/

namespace Mettapedia.GraphTheory.FourColor

namespace Compositional

namespace CyclicMatchingRotation

open CyclicBoundaryMatching

/-- A map commuting with the successor is determined by the image of zero. -/
theorem rotation_of_successor {n : ℕ} (r : Fin (n+1) → Fin (n+1))
    (h : ∀ i, r (i + 1) = r i + 1) (i : Fin (n+1)) :
    r i = i + r 0 := by
  induction i using Fin.induction with
  | zero => rw [zero_add]
  | succ i ih =>
    have step : i.succ = i.castSucc + 1 := by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt (by exact i.isLt)]
      rfl
    rw [step, h, ih, add_right_comm]

private theorem offset {n : ℕ} (a b : Fin n) :
    (b - a).val = if a.val ≤ b.val then b.val - a.val else n + b.val - a.val := by
  split
  · exact Fin.sub_val_of_le (by omega)
  · exact Fin.coe_sub_iff_lt.mpr (by omega)

/-- Starting at a, the other chord must have exactly one endpoint strictly
before b and its other endpoint strictly after b. -/
theorem cross_offsets {n : ℕ} (a b c d : Fin n) :
    ChordsCross a b c d ↔
      (0 < (c-a).val ∧ (c-a).val < (b-a).val ∧ (b-a).val < (d-a).val) ∨
      (0 < (d-a).val ∧ (d-a).val < (b-a).val ∧ (b-a).val < (c-a).val) := by
  simp only [ChordsCross, offset]
  split_ifs <;> omega

theorem cross_rotate {n : ℕ} [NeZero n] (a b c d k : Fin n) :
    ChordsCross (a+k) (b+k) (c+k) (d+k) ↔ ChordsCross a b c d := by
  simp only [cross_offsets, add_sub_add_right_eq_sub]

theorem noncrossing_rotate {n : ℕ} [NeZero n] (k : Fin n) (mate : Fin n → Fin n)
    (h : IsNoncrossingMatching mate) :
    IsNoncrossingMatching (fun i => mate (i - k) + k) := by
  intro i j
  have t := (cross_rotate (i-k) (mate (i-k)) (j-k) (mate (j-k)) k).not.mpr (h _ _)
  simpa only [sub_add_cancel] using t

theorem eq_add_of_commutes_with_rotation :
    ∀ r : Fin 5 → Fin 5, (∀ i, r (i + 1) = r i + 1) →
      ∀ i : Fin 5, r i = i + r 0 :=
  rotation_of_successor (n := 4)

theorem isNoncrossingMatching_of_rotation_conj :
    ∀ (k : Fin 5) (mate : Fin 5 → Fin 5),
      IsNoncrossingMatching mate →
      IsNoncrossingMatching (fun i => mate (i - k) + k) :=
  noncrossing_rotate

/-- Transfer noncrossing between two coordinate systems conjugate under an
equivalence commuting with the rotation. -/
theorem isNoncrossingMatching_conj_of_commutes
    (τ : Fin 5 ≃ Fin 5) (hτ : ∀ i, τ (i + 1) = τ i + 1)
    (mate : Fin 5 → Fin 5) (hmate : IsNoncrossingMatching mate) :
    IsNoncrossingMatching (fun i => τ (mate (τ.symm i))) := by
  have hadd : ∀ i : Fin 5, τ i = i + τ 0 :=
    eq_add_of_commutes_with_rotation τ hτ
  have hsymm : ∀ i : Fin 5, τ.symm i = i - τ 0 := by
    intro i
    apply τ.injective
    rw [Equiv.apply_symm_apply, hadd, sub_add_cancel]
  have heq : (fun i => τ (mate (τ.symm i))) =
      fun i => mate (i - τ 0) + τ 0 := by
    funext i
    rw [hsymm, hadd]
  rw [heq]
  exact isNoncrossingMatching_of_rotation_conj (τ 0) mate hmate

end CyclicMatchingRotation

end Compositional

end Mettapedia.GraphTheory.FourColor
