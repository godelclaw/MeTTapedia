import Mettapedia.Combinatorics.WitnessRigidity.SkipLawIsolated

/-!
# Averaging a selected family over finite observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
open Finset CrossMass CrossRead
open scoped Classical

variable {I : Type*}

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {P Q : X → Prop}

def keep (μ : X → ℝ) (P : X → Prop) (x : X) : ℝ := if P x then μ x else 0

def bulk (μ : X → ℝ) (P : X → Prop) := ∑ x, keep μ P x

omit [Fintype X] [Fintype Y] in
theorem kept {x : X} (h : keep μ P x ≠ 0) : μ x ≠ 0 ∧ P x := by
  by_cases hp : P x <;> simp_all [keep]

omit [Fintype X] [Fintype Y] in
theorem keep_pos (h : ∀ x, 0 ≤ μ x) (P : X → Prop) (x : X) : 0 ≤ keep μ P x := by
  unfold keep;split;exact h _;exact le_rfl

omit [Fintype X] [Fintype Y] in
theorem keep_le (h : ∀ x, 0 ≤ μ x) (P : X → Prop) (x : X) : keep μ P x ≤ μ x := by
  unfold keep;split;exact le_rfl;exact h _

omit [Fintype Y] in
theorem bulk_pos (h : ∀ x, 0 ≤ μ x) (P : X → Prop) : 0 ≤ bulk μ P :=
  sum_nonneg fun _ _ => keep_pos h _ _

omit [Fintype Y] in
theorem bulk_mono (h : ∀ x, 0 ≤ μ x) (hp : ∀ x, μ x ≠ 0 → P x → Q x) :
    bulk μ P ≤ bulk μ Q := by
  apply sum_le_sum
  intro x _
  by_cases hx : μ x = 0
  · simp [keep,hx]
  by_cases hh : P x
  · simp [keep,hh,hp x hx hh]
  · simpa only [keep,hh,ite_false] using keep_pos h Q x

omit [Fintype Y] in
theorem from_bulk (hb : 0 < bulk μ P) : ∃ x, μ x ≠ 0 ∧ P x := by
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hb.ne'
  exact ⟨x,kept hx⟩

theorem cover (h : ∀ x, 0 ≤ μ x) {f : Y → X → Prop}
    (hc : ∀ x, μ x ≠ 0 → P x → ∃ y, f y x) : bulk μ P ≤ ∑ y, bulk μ (f y) := by
  unfold bulk
  rw [sum_comm (s := (univ : Finset Y))]
  apply sum_le_sum
  intro x _
  by_cases hh : keep μ P x = 0
  · rw [hh]
    exact sum_nonneg fun _ _ => keep_pos h _ _
  obtain ⟨y,hy⟩ := hc x (kept hh).1 (kept hh).2
  refine le_trans ?_ (single_le_sum (f := fun y => keep μ (f y) x)
    (fun _ _ => keep_pos h _ _) (mem_univ y))
  simp [keep,(kept hh).2,hy]

theorem fibers (μ : X → ℝ) (P : X → Prop) (g : X → Y) :
    (∑ y, bulk μ (fun x => P x ∧ g x = y)) = bulk μ P := by
  unfold bulk
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp [keep,h]

theorem avg_fiber {g : X → Y} (h : ∀ x, 0 ≤ μ x) (hb : 0 < bulk μ P) :
    ∃ z, μ z ≠ 0 ∧ P z ∧ bulk μ P * bulk μ (fun x => g x = g z) ≤
      (∑ x, μ x) * bulk μ (fun x => P x ∧ g x = g z) := by
  let a y := bulk μ (fun x => P x ∧ g x = y)
  let b y := bulk μ (fun x => g x = y)
  have he : ∑ y, b y = ∑ x, μ x := by simpa [b,bulk,keep] using fibers μ (fun _ => True) g
  have he' : ∑ y, a y = bulk μ P := fibers μ P g
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ y, a y) ≠ 0 by rw [he']; exact hb.ne')
  by_contra! hn
  have hd (j : Y) (hj : a j ≠ 0) : (∑ x, μ x) * a j < bulk μ P * b j := by
    obtain ⟨z,hz,hp,rfl⟩ := from_bulk ((bulk_pos h _).lt_of_ne (Ne.symm hj))
    exact hn z hz hp
  have hu : ∑ j, (∑ x, μ x) * a j < ∑ j, bulk μ P * b j := by
    refine sum_lt_sum (fun j _ => ?_) ⟨y,mem_univ _,hd y hy⟩
    by_cases hj : a j = 0
    · rw [hj,mul_zero]
      exact mul_nonneg hb.le (bulk_pos h _)
    · exact (hd j hj).le
  rw [← mul_sum,← mul_sum,he,he',mul_comm] at hu
  exact lt_irrefl _ hu

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
