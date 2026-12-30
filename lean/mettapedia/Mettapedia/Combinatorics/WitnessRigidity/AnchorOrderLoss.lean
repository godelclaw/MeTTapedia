import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCapacity

/-!
# Comparison at every block length with a fixed polynomial loss
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


theorem poly {r b C : ℝ} (hb : 0 ≤ b) (k : ℕ)
    (h : ∀ d : ℕ, 0 < d → r^d ≤ C * (d : ℝ)^k * b^d) : r ≤ b := by
  by_contra! hlt
  have pos := hb.trans_lt hlt
  have lim : Tendsto (fun d : ℕ => C * (d : ℝ)^k * (b/r)^d) atTop (𝓝 0) := by
    have e := (tendsto_pow_const_mul_const_pow_of_lt_one k (div_nonneg hb pos.le)
      ((div_lt_one pos).mpr hlt)).const_mul C
    simpa only [mul_assoc,mul_zero] using e
  obtain ⟨d,e,hd⟩ := ((lim.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_gt_atTop 0)).exists
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos pos _)] at e
  exact e.not_ge (h d hd)

theorem remove_poly {r b : ℝ} (hb : 0 ≤ b) (m k : ℕ)
    (h : ∀ d : ℕ, 0 < d → r^d ≤ ((m : ℝ)*d+1)^k * b^d) : r ≤ b := by
  apply poly (C := ((m : ℝ)+1)^k) hb k
  intro d hd
  refine (h d hd).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [← mul_pow,add_mul,one_mul]
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right (by exact_mod_cast hd) _) _

theorem root_upper {s u : ℝ} {a : ℕ → ℕ} (ht : Tendsto (root a) atTop (𝓝 s))
    (hu : 0 ≤ u) (hh : ∀ n : ℕ, 0 < n → (a n : ℝ) ≤ u^n) : s ≤ u := by
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hl := Real.rpow_le_rpow (by positivity) (hh n hn) (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  rwa [Real.pow_rpow_inv_natCast hu hn.ne'] at hl

theorem root_lower {s u : ℝ} {a : ℕ → ℕ} (ht : Tendsto (root a) atTop (𝓝 s))
    (hu : 0 ≤ u) (hh : ∀ n : ℕ, 0 < n → u^n ≤ (a n : ℝ)) : u ≤ s := by
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hl := Real.rpow_le_rpow (by positivity) (hh n hn) (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  rwa [Real.pow_rpow_inv_natCast hu hn.ne'] at hl

variable [Fintype X]

theorem blocks (R : X → X → Prop) (hc : Normal c) (m n : ℕ) (hn : 0 < n) :
    cost R c (m*n) ≤ cost R c m ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · simp [hz]
    rw [Nat.mul_succ,pow_succ]
    exact (submul _ hc _ _).trans (Nat.mul_le_mul_right _ (ih (Nat.pos_of_ne_zero hz)))

theorem Rate.compare {T : X → X → Prop} {p : X → X → ℝ} {r s : ℝ}
    (hr : Rate (cost R c) r) (hs : Rate (cost T p) s) (hp : Normal p)
    (k : ℕ) (h : ∀ n, cost R c n ≤ (n+1)^k * cost T p n) : r ≤ s := by
  apply root_lower hs.2.2 (zero_le_one.trans hr.1)
  intro m _
  apply remove_poly (by positivity) m k
  intro n hn
  rw [← pow_mul]
  apply (hr.2.1 _).trans
  exact_mod_cast (h (m*n)).trans (Nat.mul_le_mul_left _ (blocks T hp m n hn))

theorem alpha_compare {T : X → X → Prop} {p : X → X → ℝ} {r s : ℝ}
    (hr : Envelope (alpha R c) r) (hs : Envelope (alpha T p) s) (hc : Normal c)
    (k : ℕ) (h : ∀ n, alpha R c n ≤ (n+1)^k * alpha T p n) : r ≤ s := by
  apply root_upper hr.2.2 hs.1
  intro m hm
  apply remove_poly (pow_nonneg hs.1 _) m k
  intro n hn
  have he : alpha R c m ^ n ≤ alpha R c (m*n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hz : n = 0
      · simp [hz]
      rw [Nat.mul_succ,pow_succ]
      exact (Nat.mul_le_mul_right _ (ih (Nat.pos_of_ne_zero hz))).trans (supermul R hc _ _)
  rw [← pow_mul]
  exact le_trans (b := ((m : ℝ)*n+1)^k * alpha T p (m*n))
    (by exact_mod_cast he.trans (h _)) (mul_le_mul_of_nonneg_left
      (hs.2.1 _ (Nat.mul_pos hm hn)) (by positivity))
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
