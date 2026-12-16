import Mettapedia.Combinatorics.WitnessRigidity.Alignment
import Mathlib.Tactic.LinearCombination

/-!
# Signed two-bit couplings

A two-bit signed table is determined by its total, two means and one
mixed moment. When covariance equals both variances, incompatible means
over a field of characteristic different from two require all four
corners. Compatible means always admit a point with matching residuals.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {α K : Type*} [Field K] {T : Finset α} {w u v : α → K} {g h : K}

/-- The diagonal and mixed second moments agree after orienting the bits. -/
structure Joint (T : Finset α) (w u v : α → K) (g h : K) : Prop where
  total : (∑ x ∈ T, w x) ≠ 0
  fst : ∀ x ∈ T, u x = 0 ∨ u x = 1
  snd : ∀ x ∈ T, v x = 0 ∨ v x = 1
  left : ∑ x ∈ T, w x * u x = (∑ x ∈ T, w x) * g
  right : ∑ x ∈ T, w x * v x = (∑ x ∈ T, w x) * h
  mixed : ∑ x ∈ T, w x * (u x * v x) = (∑ x ∈ T, w x) * (g * (1 - (g-h)))
  variance : g * (1-g) = h * (1-h)

namespace Joint

variable (q : Joint T w u v g h)
include q

theorem hit11 (hg : g ≠ 0) (hd : g-h ≠ 1) : ∃ x ∈ T, u x = 1 ∧ v x = 1 := by
  by_contra! hn
  have he (x) (hx : x ∈ T) : w x * (u x * v x) = 0 := by
    rcases q.fst x hx with e|e
    · simp [e]
    · have h₀ := (q.snd x hx).resolve_right (hn x hx e)
      simp [h₀]
  exact mul_ne_zero q.total (mul_ne_zero hg (sub_ne_zero.mpr (Ne.symm hd)))
    (q.mixed.symm.trans (sum_eq_zero he))

theorem hit10 (hg : g ≠ 0) (hd : g ≠ h) : ∃ x ∈ T, u x = 1 ∧ v x = 0 := by
  by_contra! hn
  have he (x) (hx : x ∈ T) : w x * (u x * v x) = w x * u x := by
    rcases q.fst x hx with e|e
    · simp [e]
    · simp [(q.snd x hx).resolve_left (hn x hx e)]
  have hs := sum_congr rfl he
  rw [q.mixed,q.left] at hs
  apply mul_ne_zero hg (sub_ne_zero.mpr hd)
  linear_combination -(mul_left_cancel₀ q.total hs)

theorem hit01 (hg : g ≠ 1) (hd : g ≠ h) : ∃ x ∈ T, u x = 0 ∧ v x = 1 := by
  by_contra! hn
  have he (x) (hx : x ∈ T) : w x * (u x * v x) = w x * v x := by
    rcases q.fst x hx with e|e
    · simp [(q.snd x hx).resolve_right (hn x hx e)]
    · simp [e]
  have hs := sum_congr rfl he
  rw [q.mixed,q.right] at hs
  apply mul_ne_zero (sub_ne_zero.mpr (Ne.symm hg)) (sub_ne_zero.mpr hd)
  linear_combination (mul_left_cancel₀ q.total hs)

theorem hit00 (hg : g ≠ 1) (hd : g-h ≠ -1) : ∃ x ∈ T, u x = 0 ∧ v x = 0 := by
  by_contra! hn
  have he (x) (hx : x ∈ T) :
      w x * (u x * v x) = w x * u x + w x * v x - w x := by
    rcases q.fst x hx with e|e
    · simp [e,(q.snd x hx).resolve_left (hn x hx e)]
    · simp [e]
  have hs := sum_congr rfl he
  rw [sum_sub_distrib,sum_add_distrib,q.mixed,q.left,q.right,← mul_add,← mul_sub_one] at hs
  apply mul_ne_zero (sub_ne_zero.mpr (Ne.symm hg)) (sub_ne_zero.mpr hd)
  linear_combination (mul_left_cancel₀ q.total hs)

theorem complementary (hd : g ≠ h) : g+h = 1 := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (g-h)*(g+h-1) = 0 from by
    linear_combination -q.variance)).resolve_left (sub_ne_zero.mpr hd)

/-- Over characteristic two, the difference between the two means is
always binary. In other characteristics, two distinct nonbinary means
force all four corners to occur. -/
theorem four (hc : (2:K) ≠ 0) (hg : g ≠ 0) (hg' : g ≠ 1) (hd : g ≠ h) : 4 ≤ T.card := by
  classical
  have he := q.complementary hd
  have hp : g-h ≠ 1 := by
    intro e
    apply mul_ne_zero hc (sub_ne_zero.mpr hg')
    linear_combination he + e
  have hm : g-h ≠ -1 := by
    intro e
    apply mul_ne_zero hc hg
    linear_combination he + e
  obtain ⟨x,hx,ux,vx⟩ := q.hit00 hg' hm
  obtain ⟨y,hy,uy,vy⟩ := q.hit01 hg' hd
  obtain ⟨z,hz,uz,vz⟩ := q.hit10 hg hd
  obtain ⟨t,ht,ut,vt⟩ := q.hit11 hg hp
  let B : Finset (K × K) := {(0,0),(0,1),(1,0),(1,1)}
  have hb : B ⊆ T.image (fun i => (u i,v i)) := by
    intro b hi
    simp only [B,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact mem_image.mpr ⟨x,hx,by rw [ux,vx]⟩
    · exact mem_image.mpr ⟨y,hy,by rw [uy,vy]⟩
    · exact mem_image.mpr ⟨z,hz,by rw [uz,vz]⟩
    · exact mem_image.mpr ⟨t,ht,by rw [ut,vt]⟩
  have hc' : B.card = 4 := by simp [B]
  exact hc' ▸ (card_le_card hb).trans card_image_le

theorem match_of_means (h₀ : g ≠ 0 → g ≠ 1 → (2:K) ≠ 0 → g = h) :
    ∃ x ∈ T, u x - g = v x - h := by
  by_cases hd : g = h
  · by_cases hg : g = 0
    · obtain ⟨x,hx,hu,hv⟩ := q.hit00 (by simp [hg]) (by simp [hd])
      exact ⟨x,hx,by rw [hd,hu,hv]⟩
    · obtain ⟨x,hx,hu,hv⟩ := q.hit11 hg (by simp [hd])
      exact ⟨x,hx,by rw [hd,hu,hv]⟩
  have he := q.complementary hd
  by_cases hg : g = 0
  · obtain ⟨x,hx,hu,hv⟩ := q.hit01 (by simp [hg]) hd
    exact ⟨x,hx,by rw [hu,hv]; linear_combination he - 2*hg⟩
  obtain ⟨x,hx,hu,hv⟩ := q.hit10 hg hd
  refine ⟨x,hx,?_⟩
  rw [hu,hv]
  by_cases hn : g = 1
  · linear_combination he - 2*hn
  · have hc : (2:K) = 0 := Classical.byContradiction fun hc => hd (h₀ hg hn hc)
    linear_combination he - (g-1)*hc

end Joint

end Mettapedia.Combinatorics.WitnessRigidity
