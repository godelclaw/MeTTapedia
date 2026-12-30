import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthFreeze
import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthViable

/-!
# A logarithmic potential for shared terms
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {p : ℝ} {C : Finset W} {T : W → Pins I} {w d l : ℕ}

variable {B : K → Finset W} {k : K} {A H : ℝ}

variable [Fintype K] {R U : ℝ}

theorem log_progress {m n h : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : n+h ≤ m) :
    h ≤ m*(log m - log n) := by
  have he := Real.log_le_sub_one_of_pos (div_pos hn hm)
  rw [Real.log_div hn.ne' hm.ne'] at he
  have ht := mul_le_mul_of_nonneg_left he hm.le
  rw [mul_sub m (n/m),mul_div_cancel₀ _ hm.ne'] at ht
  linarith

theorem estimate_change {m n h x y z : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : n+h ≤ m)
    (hu : 1 ≤ U) (hr : 0 ≤ R) (hz : y ≤ x+z)
    (he : R*log m + 2*U*x ≤ R*log n + 2*U*y) :
    R*h ≤ 2*U*z*m := by
  have ht : R*(log m - log n) ≤ 2*U*z := by
    linarith only [he,mul_le_mul_of_nonneg_left hz (show 0 ≤ 2*U by linarith)]
  linarith only [mul_le_mul_of_nonneg_left (log_progress hm hn hh) hr,
    mul_le_mul_of_nonneg_right ht hm.le]

def region (s : Pins I) (R : ℝ) :=
  univ.filter (fun q => Refines q s ∧ ((fresh s q).card : ℝ) ≤ R)

theorem mem_region : q ∈ region s R ↔ Refines q s ∧ ((fresh s q).card : ℝ) ≤ R := by
  simp [region]

theorem region_self (s : Pins I) (h : 0 ≤ R) : s ∈ region s R :=
  mem_region.mpr ⟨.refl _,by simpa [fresh_self] using h⟩

def potential (s : Pins I) (R U : ℝ) (M : Pins I → Finset K) (q : Pins I) :=
  R*log (M q).card + 2*U*(fresh s q).card

theorem minimum {M : Pins I → Finset K} (hr : 0 ≤ R) (hu : 1 ≤ U)
    (hk : log (Fintype.card K) ≤ U) (hm : ∀ q ∈ region s R, (M q).Nonempty) :
    ∃ q ∈ region s R, 2*((fresh s q).card : ℝ) ≤ R ∧
      ∀ u ∈ region s R, potential s R U M q ≤ potential s R U M u := by
  have hs := region_self s hr
  obtain ⟨q,hq,hl⟩ := exists_min_image (region s R) (potential s R U M) ⟨s,hs⟩
  refine ⟨q,hq,?_,hl⟩
  have hm' : (1:ℝ) ≤ (M q).card := by exact_mod_cast card_pos.mpr (hm q hq)
  have he : (0:ℝ) < (M s).card := by exact_mod_cast card_pos.mpr (hm s hs)
  have hk' : log (M s).card ≤ U :=
    (Real.log_le_log he (by exact_mod_cast card_le_univ (M s))).trans hk
  have ht := hl s hs
  simp only [potential,fresh_self,card_empty,Nat.cast_zero,mul_zero,add_zero] at ht
  apply le_of_mul_le_mul_left _ (show 0 < U by linarith)
  linarith only [ht,mul_nonneg hr (Real.log_nonneg hm'),mul_le_mul_of_nonneg_left hk' hr]

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
