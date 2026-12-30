import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthLong

/-!
# An upper tail for the failure of an arbitrary signed DNF
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {p : ℝ} {C : Finset W} {T : W → Pins I} {w d l : ℕ}

/-- Along refinements, the upper completion may lose at most the specified
number of ones before the DNF can fail. Long terms consume one unit of
this budget each. Every other trial succeeds with probability at least
$p^w$, even conditional on the earlier choices and outcomes. -/
theorem tail (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : (long T C w s).card ≤ l)
    (ht : ∀ q, Refines q s → zeros q < zeros s + d + l → DNF T C (upper q)) :
    fail p T C s ≤ (1-p^w)^d := by
  generalize he : d+l = n
  induction n generalizing s d l with
  | zero =>
    have : d = 0 := by omega
    simpa [this] using fail_le hp hp' T C s
  | succ n ih =>
    cases d with
    | zero => simpa using fail_le hp hp' T C s
    | succ d =>
      obtain ⟨y,hy,hu⟩ := ht s (.refl s) (by omega)
      by_cases hw : width s (T y) ≤ w
      · rw [pow_succ']
        refine (one_test (a := (1-p^w)^d) hp hp' hy hu ?_).trans
          (mul_le_mul_of_nonneg_right (sub_le_sub_left
            (pow_le_pow_of_le_one hp hp' hw) _) (pow_nonneg (decays hp hp' w).1 d))
        intro q hq hz _
        exact ih (d := d) ((card_le_card (long_sub hq)).trans hl)
          (fun u he hh => ht u (he.trans hq) (by omega)) (by omega)
      have ht' : y ∈ long T C w s := mem_long.mpr ⟨hy,⟨_,upper_fits s,hu⟩,lt_of_not_ge hw⟩
      refine (one_test (a := (1-p^w)^(d+1)) hp hp' hy hu ?_).trans
        (mul_le_of_le_one_left (pow_nonneg (decays hp hp' w).1 _) (decays hp hp' _).2)
      intro q hq hz hdead
      have hh := long_lt hq ht' hdead
      exact ih (d := d+1) (by omega : (long T C w q).card ≤ l-1)
        (fun u he hb => ht u (he.trans hq) (by omega)) (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
