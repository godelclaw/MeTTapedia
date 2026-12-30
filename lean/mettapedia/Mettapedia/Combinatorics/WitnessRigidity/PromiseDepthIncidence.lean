import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthSharing

/-!
# Lower bounds on the price of a shared layer of signed terms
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

variable [Fintype W] {a c r δ α β : ℝ}

theorem incidence (T : W → Pins I) (B : K → Finset W) (w l : ℕ) (s : Pins I) :
    (l : ℝ) * (pool T B w l s).card ≤ ∑ y, ((carriers T B w l s y).card : ℝ) := by
  let V := pool T B w l s
  have he (y) : ((carriers T B w l s y).card : ℝ) =
      ∑ k ∈ V, hit (y ∈ long T (B k) w s) := by
    unfold carriers
    rw [← sum_boole]
    exact sum_congr rfl fun _ _ => by simp [hit]
  have hw (k : K) :
      (∑ y, hit (y ∈ long T (B k) w s)) = ((long T (B k) w s).card : ℝ) := by
    rw [← show (univ.filter fun y => y ∈ long T (B k) w s) = long T (B k) w s by ext;simp]
    rw [← sum_boole]
    exact sum_congr rfl fun _ _ => by simp [hit]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [hw]
  have hg (k) (hk : k ∈ V) : (l : ℝ) ≤ (long T (B k) w s).card := by
    exact_mod_cast (mem_pool.mp hk).2.le
  exact le_trans (by simp [V,mul_comm]) (sum_le_sum hg)

theorem weighted (ha : 1 ≤ a) (hr : 0 ≤ r) (ht : Live s t)
    (hw : w ≤ width s t) :
    a^w * r * (fresh s t).card ≤ price a (1+r) s t := by
  rw [price_live ht,mul_assoc]
  refine mul_le_mul (pow_le_pow_right₀ ha hw) ?_ (by positivity) (by positivity)
  have := one_add_mul_le_pow (show (-2:ℝ) ≤ r by linarith) (fresh s t).card
  linarith

omit [Fintype W] in
theorem charges (hq : Refines q s) (h : Shared T B w l s q R U)
    (ha : 1 ≤ a) (hr : 0 ≤ r) (hu : 0 ≤ U) (y : W) :
    a^w * r * (R * (carriers T B w l q y).card) ≤
      2*U * price a (1+r) s (T y) * (pool T B w l q).card := by
  by_cases hn : (carriers T B w l q y).Nonempty
  · obtain ⟨k,hk⟩ := hn
    obtain ⟨_,hl,hw⟩ := mem_long.mp (long_sub hq (mem_carriers.mp hk).2)
    apply (mul_le_mul_of_nonneg_left (h y) (by positivity : 0 ≤ a^w*r)).trans
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (weighted ha hr hl hw.le) (by positivity : 0 ≤ 2*U))
      (Nat.cast_nonneg (pool T B w l q).card (α := ℝ))
    linarith only [he]
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero,mul_zero]
  have := price_nonneg ha (show 1 ≤ 1+r by linarith) s (T y)
  positivity

theorem cost_bound (hq : Refines q s) (h : Shared T B w l s q R U)
    (hn : (pool T B w l q).Nonempty) (ha : 1 ≤ a) (hr : 0 ≤ r)
    (hu : 0 ≤ U) (hR : 0 ≤ R) :
    a^w * r * R * l ≤ 2*U*bill a (1+r) T s := by
  have hi := sum_le_sum (s := univ) (fun y _ => charges hq h ha hr hu y)
  rw [← mul_sum,← mul_sum,← sum_mul,← mul_sum] at hi
  have hp : (0:ℝ) < (pool T B w l q).card := by exact_mod_cast card_pos.mpr hn
  apply le_of_mul_le_mul_right _ hp
  apply le_trans _ hi
  rw [mul_assoc (a^w*r*R),mul_assoc (a^w*r)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (incidence ..) hR) (by positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
