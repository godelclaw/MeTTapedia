import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthCompletion

/-!
# A signed DNF can be tested using only positive literals at each step
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {p : ℝ} {C : Finset W} {T : W → Pins I} {w d l : ℕ}

/-- Testing a term true at the upper completion introduces only positive
queries. A failed test uses exactly one additional zero and removes the
term permanently. The continuation may use the positions of all the ones
seen before that zero. -/
theorem one_test (hp : 0 ≤ p) (hp' : p ≤ 1) {y : W} (hy : y ∈ C)
    (ht : Fits (T y) (upper s)) {a : ℝ}
    (h : ∀ q, Refines q s → zeros q = zeros s + 1 → ¬ Live q (T y) → fail p T C q ≤ a) :
    fail p T C s ≤ (1-p^width s (T y))*a := by
  generalize he : width s (T y) = k
  induction k generalizing s with
  | zero =>
    rw [pow_zero,sub_self,zero_mul]
    refine mean_le (sample_law hp hp' s) fun x hx => ?_
    have hd : DNF T C x := ⟨y,hy,(sample_fits hx).restrict (forced ht he)⟩
    simp [hd]
  | succ k ih =>
    obtain ⟨i,hi⟩ := card_pos.mp
      (show 0 < (positive s (T y)).card from (show 0 < width s (T y) by omega))
    have hf := (mem_positive.mp hi).1
    have hu := h _ (refine_pin hf false) (by simp [pin_count hf]) (dead hi)
    have hw := pin_width hi true
    have hv : fail p T C (pin s i true) ≤ (1-p^k)*a := by
      apply ih (s := pin s i true)
      · rwa [upper_pin hf]
      · intro q hq hz hl
        apply h _ (hq.trans (refine_pin hf _)) _ hl
        simpa [pin_count hf] using hz
      · omega
    rw [fail_pin p hf]
    apply (add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left hv hp)).trans_eq
    rw [pow_succ]
    ring

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
