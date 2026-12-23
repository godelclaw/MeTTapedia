import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportRoot

/-!
# Recovering an arbitrary finite tree cost from its thresholds

A level may have points whose branches have already ended. Such points
belong to no cluster at that level.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


theorem widths (s : Finset ℝ) (hn : ∀ t ∈ s, 0 ≤ t) :
    ∃ w : ℝ → ℝ, (∀ t ∈ s, 0 ≤ w t) ∧
      ∀ a ∈ s, ∑ t ∈ s, w t * bit (· ≤ a) t = a := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0,by simp⟩
  | insert x s hx ih =>
    obtain ⟨w,hw,he⟩ := ih (fun t ht => hn _ (mem_insert_of_mem ht))
    have hxs : x ∉ s := fun hs => (hx x hs).false
    have hl : ∑ t ∈ s, w t ≤ x := by
      rcases s.eq_empty_or_nonempty with h|h
      · rw [h,sum_empty]
        exact hn _ (mem_insert_self _ _)
      let y := s.max' h
      have hy : y ∈ s := s.max'_mem h
      apply le_trans _ (hx y hy).le
      conv_rhs => rw [← he y hy]
      exact le_of_eq (sum_congr rfl fun t ht => by simp [bit,show t ≤ y from s.le_max' t ht])
    refine ⟨fun t => if t = x then x - ∑ u ∈ s, w u else w t,?_,?_⟩
    · intro t ht
      dsimp only
      split
      · exact sub_nonneg.mpr hl
      · exact hw _ ((mem_insert.mp ht).resolve_left ‹_›)
    intro a ha
    dsimp only
    rw [sum_insert hxs]
    have hsum : ∑ t ∈ s, (if t = x then x - ∑ u ∈ s, w u else w t) * bit (· ≤ a) t =
        ∑ t ∈ s, w t * bit (· ≤ a) t :=
      sum_congr rfl fun t ht => by rw [ite_eq_right (hx _ ht).ne]
    rw [hsum,ite_eq_left rfl]
    rcases mem_insert.mp ha with rfl|hs
    · have hsum' : ∑ t ∈ s, w t * bit (· ≤ a) t = ∑ t ∈ s, w t :=
        sum_congr rfl fun t ht => by simp [bit,(hx t ht).le]
      rw [hsum']
      simp [bit]
    rw [he a hs]
    simp [bit,(hx a hs).not_ge]

variable {X : Type*} [Fintype X] {d : X → X → ℝ}

def classes (d : X → X → ℝ) (r : X) (t : ℝ) : Finset (X → Prop) :=
  univ.image (ball d r t)

theorem Four.meet (h : Four d) (r : X) (t : ℝ) (x y : X) :
    (∑ s ∈ classes d r t, bit s x * bit s y) = bit (· ≤ share d r x y) t := by
  have ha (s : X → Prop) (hs : s ∈ classes d r t) (hx : s x) : s = ball d r t x := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hs
    exact h.ball_eq hx
  unfold classes
  rw [sum_eq_single_of_mem (ball d r t x) (mem_image_of_mem _ (mem_univ x))]
  · have hh (hy : ball d r t x y) : ball d r t x x :=
      h.inside (z := y) (by unfold ball; rw [h.symm]; exact hy)
        (by unfold ball; rw [h.symm]; exact hy)
    change _ = if ball d r t x y then 1 else 0
    by_cases hy : ball d r t x y
    · simp [bit,hy,hh hy]
    simp [bit,hy]
  intro s hs hne
  simp [bit,show ¬ s x from fun hx => hne (ha s hs hx)]

def layer (d : X → X → ℝ) (r : X) (t : ℝ) (x y : X) :=
  ∑ s ∈ classes d r t, split s s x y

theorem Four.layer_eq (h : Four d) (r : X) (t : ℝ) (x y : X) :
    layer d r t x y = bit (· ≤ share d r x x) t + bit (· ≤ share d r y y) t -
      2 * bit (· ≤ share d r x y) t := by
  rw [← h.meet, ← h.meet, ← h.meet, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  by_cases hx : s x <;> by_cases hy : s y <;> norm_num [split,mismatch,bit,hx,hy]



def levels (d : X → X → ℝ) (r : X) :=
  univ.image (Function.uncurry (share d r))

theorem Four.decomposition (h : Four d) (r : X) :
    ∃ w : ℝ → ℝ, (∀ t ∈ levels d r, 0 ≤ w t) ∧
      ∀ x y, ∑ t ∈ levels d r, w t * layer d r t x y = d x y := by
  obtain ⟨w,hw,he⟩ := widths (levels d r) (by
    intro t ht
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp ht
    exact h.share_nn r x y)
  refine ⟨w,hw,fun x y => ?_⟩
  have hh (a b : X) : share d r a b ∈ levels d r :=
    mem_image_of_mem (Function.uncurry (share d r)) (mem_univ (a,b))
  simp_rw [h.layer_eq,mul_sub,mul_add,mul_left_comm (w _) 2]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,he _ (hh x x),he _ (hh y y),he _ (hh x y)]
  simp only [share,h.1]
  ring

end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
