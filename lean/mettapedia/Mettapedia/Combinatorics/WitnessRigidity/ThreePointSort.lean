import Mettapedia.Combinatorics.WitnessRigidity.ThreePointMove

/-!
# Three-point sorting on every finite lattice
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

variable [Fintype X] {p q : X → ℝ}

def Sorted (q : X → ℝ) :=
  ∀ x, 0 < q x → ∀ y, 0 < q y → x ≤ y ∨ y ≤ x

theorem maximal (hq : q ∈ Allowed p f)
    (hm : IsMaxOn (fun r => mean r reward) (Allowed p f) q)
    (hx : 0 < q x) (hy : 0 < q y) (hn : ¬(x ≤ y ∨ y ≤ x)) :
    0 < mean (move q x y (min (q x) (q y))) f := by
  let d := min (q x) (q y)
  have hd : 0 < d := lt_min hx hy
  have hr := leftOver_range hq.1 hn hd.le (min_le_left _ _) (min_le_right _ _)
  apply lt_of_not_ge
  intro hh
  have he : move q x y d ∈ Allowed p f :=
    ⟨move_nonneg (fun a => (hr a).1) hd.le,same_move hq.2.1 _ _ _,hh⟩
  have hu : mean (move q x y d) reward ≤ mean q reward := hm he
  rw [mean_move] at hu
  exact hu.not_gt (lt_add_of_pos_right _ (mul_pos hd (sub_pos.mpr (improves hn))))

theorem stuck (hq : q ∈ Allowed p f)
    (hm : IsMaxOn (fun r => mean r reward) (Allowed p f) q) :
    Stuck (fun x => 0 < q x) f := by
  intro x hx y hy
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have he := maximal hq hm hx hy hn
  rw [mean_move] at he
  exact sub_pos.mp (pos_of_mul_pos_right (by linarith [hq.2.2] :
    0 < min (q x) (q y) * (f (x ⊓ y) + f (x ⊔ y) - (f x + f y))) (lt_min hx hy).le)

theorem maximal_sorted (h : Test f) (hq : q ∈ Allowed p f)
    (hm : IsMaxOn (fun r => mean r reward) (Allowed p f) q) : Sorted q := by
  by_cases hp : ∃ a, 0 < q a ∧ 0 < f a
  · have hn : ∃ b, 0 < q b ∧ f b < 0 := by
      by_contra hb
      obtain ⟨a,ha,ha'⟩ := hp
      apply hq.2.2.not_gt
      refine sum_pos' ?_ ⟨a,mem_univ _,mul_pos ha ha'⟩
      intro b _
      rcases (hq.1 b).eq_or_lt with he|he
      · simp [← he]
      exact mul_nonneg he.le (le_of_not_gt fun h' => hb ⟨b,he,h'⟩)
    exact (stuck hq hm).mixed h hp hn
  intro x hx y hy
  by_contra hn
  have hd := (lt_min hx hy).le
  have hr := leftOver_range hq.1 hn hd (min_le_left _ _) (min_le_right _ _)
  exact (maximal hq hm hx hy hn).not_ge (move_pass h
    (fun z hz => le_of_not_gt fun h' => hp ⟨z,hz,h'⟩) hx hy hd hr)

/-- Preserve every modular statistic simultaneously. Neither
distributivity nor submodularity of the threshold loss is assumed. -/
theorem Test.sort (h : Test f) (hn : ∀ a, 0 ≤ p a) (hp : mean p f ≤ 0) :
    ∃ q, (∀ a, 0 ≤ q a) ∧ Same p q ∧ mean q f ≤ 0 ∧ Sorted q := by
  have he : p ∈ Allowed p f := ⟨hn,fun _ _ => rfl,hp⟩
  obtain ⟨q,hq,hm⟩ := (allowed_compact p f).exists_isMaxOn ⟨p,he⟩
    (continuous_mean reward).continuousOn
  exact ⟨q,hq.1,hq.2.1,hq.2.2,maximal_sorted h hq hm⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
