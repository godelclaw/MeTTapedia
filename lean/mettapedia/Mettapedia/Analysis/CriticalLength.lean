import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total length from a finite set of critical values

A noisy iteration spends the square of a displacement in energy.
If energies at small displacements are within order 4/3 of one
of finitely many levels, a signed fourth root across each level
pays for the displacement itself. The estimate is uniform over
the initial point and permits changes of direction in energy.
-/

set_option autoImplicit false
noncomputable section

open Finset

namespace Mettapedia.Analysis.CriticalLength

def root (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

lemma root_nonneg (x : ℝ) : 0 ≤ root x := Real.sqrt_nonneg _

lemma root_mono : Monotone root :=
  fun _ _ h => Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

lemma root_pow (x : ℝ) : root x ^ 4 = max x 0 := by
  rw [show 4 = 2*2 by decide, pow_mul,root,Real.sq_sqrt (Real.sqrt_nonneg _)]
  rcases le_total x 0 with h|h
  · rw [Real.sqrt_eq_zero_of_nonpos h,max_eq_right h]; norm_num
  · rw [Real.sq_sqrt h,max_eq_left h]

lemma root_le {x t : ℝ} (ht : 0 ≤ t) (hx : x ≤ t^4) : root x ≤ t := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) ht
  rw [root_pow]
  exact max_le hx (by positivity)

lemma root_sub {x y : ℝ} (h : x ≤ y) : root y - root x ≤ root (y-x) := by
  have hh := pow_add_pow_le (sub_nonneg.mpr (root_mono h)) (root_nonneg x) (by decide : (4:ℕ) ≠ 0)
  rw [sub_add_cancel,root_pow,root_pow] at hh
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (root_nonneg _)
  rw [root_pow]
  have hl : max y 0 ≤ max x 0 + max (y-x) 0 :=
    max_le (by linarith only [le_max_left x 0,le_max_left (y-x) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  linarith only [hh,hl]

lemma root_slope {x y t : ℝ} (ht : 0 ≤ t) (h : x ≤ y) (hu : y ≤ t^4) :
    max y 0 - max x 0 ≤ 4*t^3 * (root y - root x) := by
  have hc := root_mono h
  have hl := root_nonneg x
  have hr := root_le ht hu
  have he : (root y)^2 + (root x)^2 ≤ 2*t^2 := by
    linarith only [pow_le_pow_left₀ (root_nonneg y) hr 2,pow_le_pow_left₀ hl (hc.trans hr) 2]
  have hs : (root y + root x) * ((root y)^2 + (root x)^2) ≤ 4*t^3 := by
    linarith only [mul_le_mul (show root y+root x ≤ 2*t by linarith only [hr,hc])
      he (by positivity) (by positivity)]
  rw [← root_pow,← root_pow]
  linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hc)]

def primitive (S : Finset ℝ) (x : ℝ) : ℝ :=
  x + ∑ a ∈ S, (root (x-a) - root (a-x))

lemma increasing (S : Finset ℝ) {x y : ℝ} (h : x ≤ y) :
    y-x ≤ primitive S y - primitive S x := by
  have hs := sum_le_sum (s := S) fun a _ => sub_le_sub
    (root_mono (sub_le_sub_right h a)) (root_mono (sub_le_sub_left h a))
  unfold primitive
  linarith only [hs]

lemma mono (S : Finset ℝ) : Monotone (primitive S) := by
  intro x y h
  linarith only [h,increasing S h]

lemma slope {S : Finset ℝ} {a x y t : ℝ} (ha : a ∈ S) (h : x ≤ y)
    (ht : 0 ≤ t) (hx : a-x ≤ t^4) (hy : y-a ≤ t^4) :
    y-x ≤ 4*t^3*(primitive S y - primitive S x) := by
  have hl := root_slope ht (sub_le_sub_left h a) hx
  have hr := root_slope ht (sub_le_sub_right h a) hy
  let f (z b : ℝ) := root (z-b) - root (b-z)
  have he : f y a - f x a ≤ primitive S y - primitive S x := by
    have hs : f y a - f x a ≤ ∑ b ∈ S, (f y b - f x b) :=
      single_le_sum (f := fun b => f y b - f x b) (fun b _ =>
        sub_nonneg.mpr (sub_le_sub (root_mono (sub_le_sub_right h b))
          (root_mono (sub_le_sub_left h b)))) ha
    rw [sum_sub_distrib] at hs
    dsimp only [f,primitive] at hs ⊢
    linarith only [h,hs]
  have hu (z : ℝ) : max (z-a) 0 - max (a-z) 0 = z-a := by
    rcases le_total z a with hh|hh
    · rw [max_eq_right (sub_nonpos.mpr hh),max_eq_left (sub_nonneg.mpr hh)]; ring
    · rw [max_eq_left (sub_nonneg.mpr hh),max_eq_right (sub_nonpos.mpr hh)]; ring
  dsimp only [f] at he
  linarith only [hl,hr,hu x,hu y,mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 4*t^3)]

lemma loss (S : Finset ℝ) {x y ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (h : x-y ≤ 16*ε^2) :
    primitive S x - primitive S y ≤ (16+4*S.card) * Real.sqrt ε := by
  have he := Real.sq_sqrt hε
  rcases le_total x y with hl|hl
  · exact (sub_nonpos.mpr (mono S hl)).trans (by positivity)
  have hz : ε ≤ Real.sqrt ε := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Real.sqrt_nonneg _)
    rw [he]; nlinarith
  have hr {u v : ℝ} (hu : v ≤ u) (hu' : u-v = x-y) :
      root u - root v ≤ 2*Real.sqrt ε := by
    apply (root_sub hu).trans
    apply root_le (by positivity)
    rw [hu',mul_pow,show 4 = 2*2 by decide,pow_mul,pow_mul,he]
    linarith
  have hs := sum_le_sum (s := S) (f := fun a =>
      (root (x-a) - root (a-x)) - (root (y-a) - root (a-y)))
      (g := fun _ => 4*Real.sqrt ε) (fun a _ => by
        linarith only [hr (sub_le_sub_right hl a) (by ring),
          hr (sub_le_sub_left hl a) (by ring)])
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hs
  unfold primitive
  linarith only [hs,h,hz,mul_le_mul_of_nonneg_left hε' hε]

def cost (A C : ℝ) := 4000000*A + 16*(C+1)^3*A

lemma gain {S : Finset ℝ} {x y s A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hs : 0 < s) (h : s^2/4 ≤ y-x)
    (hc : ∀ u : ℝ, 0 < u → u ≤ 1/100 → u^3 = A*s →
      ∃ a ∈ S, |x-a| ≤ C*u^4) :
    s ≤ cost A C * (primitive S y - primitive S x) := by
  have hp : 0 < A := by linarith
  have hy : x ≤ y := by nlinarith only [h, sq_nonneg s]
  have hm := sub_nonneg.mpr (mono S hy)
  unfold cost
  rcases le_total (A*s) ((1/100:ℝ)^3) with hl|hl
  · rw [add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/100 by norm_num)
      (show ContinuousOn (fun u : ℝ => u^3) (Set.Icc 0 (1/100)) by fun_prop)
      (show A*s ∈ Set.Icc ((0:ℝ)^3) ((1/100:ℝ)^3) from ⟨by simpa using (mul_pos hp hs).le,hl⟩)
    change u^3 = A*s at he
    have hu₀ : 0 < u := lt_of_le_of_ne hu.1 (fun e => by
      rw [← e,zero_pow (by decide : (3:ℕ) ≠ 0)] at he; exact (mul_pos hp hs).ne he)
    obtain ⟨a,ha,ha'⟩ := hc u hu₀ hu.2 he
    have hs' : s ≤ u^2 := by
      have hh := mul_le_mul_of_nonneg_right hu.2 (sq_nonneg u)
      linarith only [hh, he, mul_le_mul_of_nonneg_right hA hs.le, sq_nonneg u]
    have hb : (C+1)*u^4 ≤ ((C+1)*u)^4 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by decide : (4:ℕ) ≠ 0))
        (by positivity)
    have hh := slope ha (x := x) (y := x+s^2/4) (by nlinarith)
      (by positivity : 0 ≤ (C+1)*u)
      (by linarith only [abs_le.mp ha',hb,pow_pos hu₀ 4])
      (by linarith only [abs_le.mp ha',hb,pow_le_pow_left₀ hs.le hs' 2,pow_pos hu₀ 4])
    rw [mul_pow, he] at hh
    have hg := mul_le_mul_of_nonneg_left (mono S (by linarith only [h] : x+s^2/4 ≤ y))
      (by positivity : 0 ≤ (C+1)^3*(A*s))
    apply le_of_mul_le_mul_left _ hs
    linarith only [hh,hg]
  · have hh := mul_le_mul_of_nonneg_left (increasing S hy) hp.le
    rw [add_mul]
    apply le_add_of_le_of_nonneg _ (by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_left h hp.le,mul_le_mul_of_nonneg_right hl hs.le]

/-- A deterministic length bound with an additive cost for errors.
The finite-level test is only needed on steps larger than the noise
and smaller than the inverse scale 1/(10⁶ A). -/
theorem length {S : Finset ℝ} {A C : ℝ} {N : ℕ} {q s ε : ℕ → ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hε : ∀ j < N, ε j ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ j < N, (s j)^2/2 ≤ q (j+1) - q j + 16*(ε j)^2)
    (hc : ∀ j < N, 8*ε j < s j → ∀ u : ℝ, 0 < u → u ≤ 1/100 →
      u^3 = A*s j → ∃ a ∈ S, |q j-a| ≤ C*u^4) :
    ∑ j ∈ range N, s j ≤ cost A C * (primitive S (q N) - primitive S (q 0)) +
      (8+cost A C*(16+4*S.card)) * ∑ j ∈ range N, Real.sqrt (ε j) := by
  have hp : 0 < A := by linarith
  have hk : 0 ≤ cost A C := by unfold cost; positivity
  have step (j : ℕ) (hj : j < N) : s j ≤
      cost A C * (primitive S (q (j+1)) - primitive S (q j)) +
      (8+cost A C*(16+4*S.card))*Real.sqrt (ε j) := by
    obtain ⟨hl,hu⟩ := hε j hj
    have hh := hm j hj
    rcases lt_or_ge (8*ε j) (s j) with hs|hs
    · apply le_add_of_le_of_nonneg _ (by positivity)
      refine gain hA hC (by linarith only [hs,hl]) ?_ (hc j hj hs)
      linarith only [hh,pow_le_pow_left₀ (by positivity : 0 ≤ 8*ε j) hs.le 2]
    · have hq : q j - q (j+1) ≤ 16*(ε j)^2 := by linarith only [hh,sq_nonneg (s j)]
      have he : ε j ≤ Real.sqrt (ε j) := by
        apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt hl]; nlinarith
      linarith only [hs, he, mul_le_mul_of_nonneg_left (loss S hl hu hq) hk]
  have h := sum_le_sum (s := range N) fun j hj => step j (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_range_sub (fun i => primitive S (q i))] at h
  exact h

end Mettapedia.Analysis.CriticalLength
