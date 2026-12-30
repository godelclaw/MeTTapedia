import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveAffine

/-!
# Spreading a pair increases the sum of the two interior bounds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {n k i j : ℕ} {a b x y u v t : ℝ}


theorem On.line (h : On n x y) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ {a b}, On n a b → y + d * (a - x) ≤ b := by
  obtain ⟨k,hk,t,_,_,rfl,rfl⟩ := h
  exact ⟨_,tilt_pos _ _,fun h => support hk h _⟩

theorem On.mono (h : On n x y) (ha : On n a b) (he : x ≤ a) : y ≤ b := by
  obtain ⟨d,hd,hl⟩ := h.line
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hd (sub_nonneg.mpr he))) (hl ha)

theorem On.unique (h : On n x y) (ha : On n x b) : y = b :=
  le_antisymm (h.mono ha le_rfl) (ha.mono h le_rfl)

theorem On.spread {z w : ℝ} (h : On n x y) (ha : On n a b)
    (hu : On n u v) (hz : On n z w) (hm : x+a = u+z)
    (hle : a ≤ x) (hxu : x ≤ u) : y + b ≤ v + w := by
  obtain ⟨d,_,hd⟩ := h.line
  obtain ⟨c,_,hc⟩ := ha.line
  rcases hle.eq_or_lt with he|he
  · subst a
    have := h.unique ha
    nlinarith only [this,hd hu,hd hz,congrArg (d * ·) hm]
  have hcd : c ≤ d := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr he)
    linarith only [hc h,hd ha]
  linarith only [mul_le_mul_of_nonneg_right hcd (sub_nonneg.mpr hxu),
    hc hz,hd hu,congrArg (c * ·) hm]

theorem On.chord (h : On n x y) (ha : On n a b) (hu : On n u v)
    (hax : a ≤ x) (hxu : x ≤ u) :
    (u-a)*y ≤ (u-x)*b + (x-a)*v := by
  obtain ⟨d,_,hd⟩ := h.line
  linarith only [mul_le_mul_of_nonneg_left (hd ha) (sub_nonneg.mpr hxu),
    mul_le_mul_of_nonneg_left (hd hu) (sub_nonneg.mpr hax)]

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
