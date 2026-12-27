import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawCompare

/-!
# When the highest potential gap can be paid by changing public class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C : Type*} {u : X → C} {v : Y → C} {e : X × Y → Prop}
variable {r s l k m : ℝ} {a : X → ℝ} {b : Y → ℝ}

omit [Fintype Y] in
theorem baseline (hd : Dual u v e l k a b) (hk : 0 ≤ k) (hm : k ≤ m)
    (ha : ∀ x, a x ≤ m) (hb : ∀ y, 0 ≤ b y) :
    ∃ t : C → ℝ, (∀ c, 0 ≤ t c ∧ t c ≤ m-k) ∧
      (∀ x, a x - k ≤ t (u x)) ∧ ∀ y, t (v y) ≤ b y := by
  let S (c : C) := insert 0 ((univ.filter fun x => u x = c).image fun x => a x - k)
  have hn (c : C) : (S c).Nonempty := ⟨0,mem_insert_self ..⟩
  refine ⟨fun c => (S c).max' (hn c),fun c => ⟨le_max' _ _ (mem_insert_self ..),?_⟩,?_,?_⟩
  · apply max'_le
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact sub_nonneg.mpr hm
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact sub_le_sub (ha x) le_rfl
  · intro x
    apply le_max'
    exact mem_insert_of_mem (mem_image_of_mem (fun z => a z - k) (mem_filter.mpr ⟨mem_univ x,rfl⟩))
  · intro y
    apply max'_le
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact hb y
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have := hd.inner hk (y := y) (x := x) (mem_filter.mp hx).2
    linarith

theorem Tests.low (h : Tests p q u v e r s) (hp : Law p) (hq : Law q)
    (hd : Dual u v e l k a b) (hk : 0 ≤ k) (hm : 0 ≤ m) (hl : m ≤ l)
    (ha : ∀ x, a x ≤ m) (hb : ∀ y, 0 ≤ b y) :
    mean p a - mean q b ≤ l*r + k*s := by
  have he (x y) (hv : u x = v y) (hn : ¬e (x,y)) := hd.free hv hn
  rcases le_total m k with hm'|hm'
  · have hh := h.full hp hq hm (fun x y => sub_le_self _ (hb y) |>.trans (ha x)) he
    linarith [mul_le_mul_of_nonneg_right hl h.outer.nonneg,
      mul_le_mul_of_nonneg_right hm' h.inner.nonneg]
  obtain ⟨t,ht,hu,hv⟩ := baseline hd hk hm' ha hb
  have hc : mean p (t ∘ u) - mean q (t ∘ v) ≤ (m-k)*r := by
    apply h.outer.compare hp hq (sub_nonneg.mpr hm')
    apply indicator_bound
    · exact fun x y => (sub_le_self _ (ht (v y)).1).trans (ht (u x)).2
    · intro x y hh
      simp [outside] at hh
      simp [hh]
  have hw : mean p (a - t ∘ u) - mean q (b - t ∘ v) ≤ k*(r+s) := by
    apply h.full hp hq hk
    · intro x y
      simp only [Pi.sub_apply,Function.comp_apply]
      linarith [hu x,hv y]
    · intro x y hv' hn
      simp only [Pi.sub_apply,Function.comp_apply,hv']
      exact sub_le_sub (he x y hv' hn) le_rfl
  rw [mean_sub,mean_sub] at hw
  linarith [mul_le_mul_of_nonneg_right hl h.outer.nonneg]

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
