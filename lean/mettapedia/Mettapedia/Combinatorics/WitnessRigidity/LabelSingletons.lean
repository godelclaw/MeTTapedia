import Mettapedia.Combinatorics.WitnessRigidity.LabelCollision

/-!
# Counting the deletions that uncover a missing label
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Y L : Type*} [Fintype L] {g : Ω → Y → L} {t : ℕ}

def failures (g : Ω → Y → L) (S : Finset Y) (w : Ω) :=
  ∑ d ∈ S, tick (∃ a, hits g (S.erase d) a w = 0)

def singles (f : L → ℕ) := ∑ a, tick (f a = 1)

theorem failures_le (g : Ω → Y → L) (S : Finset Y) (w : Ω) :
    failures g S w ≤ S.card := by
  simp only [failures,tick_sum]
  exact card_filter_le _ _

omit [Fintype L] in
theorem loss_one {w : Ω} {S : Finset Y} {a : L} (h : hits g S a w ≠ 0) :
    (∑ d ∈ S, tick (hits g (S.erase d) a w = 0)) ≤ tick (hits g S a w = 1) := by
  have he (d : Y) (hd : d ∈ S) (hm : hits g (S.erase d) a w = 0) :
      hits g S a w = 1 ∧ g w d = a := by
    have hh : hits g (S.erase d) a w + tick (g w d = a) = hits g S a w :=
      sum_erase_add _ _ hd
    by_cases hz : g w d = a
    · simp [hm,hz] at hh
      exact ⟨hh.symm,hz⟩
    · simp [hm,hz] at hh
      exact (h hh.symm).elim
  by_cases hs : hits g S a w = 1
  · rw [tick_true hs,← hs]
    exact sum_le_sum fun d hd => tick_mono fun hm => (he d hd hm).2
  · rw [tick_false hs]
    exact (sum_eq_zero (fun d hd => tick_false (fun hm => hs (he d hd hm).1))).le

theorem failures_le_singles {w : Ω} {S : Finset Y}
    (h : ∀ a, hits g S a w ≠ 0) :
    failures g S w ≤ singles (fun a => hits g S a w) := by
  unfold failures
  refine le_trans (sum_le_sum (s := S) fun d _ =>
    tick_exists (p := fun a => hits g (S.erase d) a w = 0)) ?_
  rw [sum_comm]
  exact sum_le_sum fun a _ => loss_one (h a)

theorem missing {f : L → ℕ} {a : L} (hf : f a = 0)
    (hq : Fintype.card L = t+1) :
    (∑ i, f i)^2 ≤ t * squares f := by
  have hh := sum_mul_sq_le_sq_mul_sq (univ.erase a) (fun _ => 1) f
  have he : (∑ i ∈ univ.erase a, f i) = ∑ i, f i :=
    by simpa [hf] using sum_erase_add univ f (mem_univ a)
  have he' : (∑ i ∈ univ.erase a, (f i)^2) = squares f :=
    by
      have hb := sum_erase_add univ (fun i => (f i)^2) (mem_univ a)
      rw [hf,show (0:ℕ)^2 = 0 by decide,Nat.add_zero] at hb
      exact hb
  simpa only [one_mul,one_pow,sum_const,card_erase_of_mem (mem_univ a),card_univ,
    hq,Nat.add_sub_cancel,smul_eq_mul,mul_one,he,he'] using hh

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
