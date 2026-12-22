import Mettapedia.Combinatorics.WitnessRigidity.MassShared

/-!
# Combining a conditional allocation with earlier observations
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {Y Z : Type*} {n k : ℕ}

def Returns (ν : Point k → ℚ) (c : ℚ) : Prop :=
  ∀ (s : ℕ) (b : Point k → ℕ), 3 * (∑ t, b t) ≤ 3^k * s →
    c * rate s ≤ ∑ t, ν t * pay (b t)

theorem Returns.lower {ν : Point k → ℚ} {c : ℚ} (h : Returns ν c)
    (u : ∀ t, 0 ≤ ν t) (p : Test (n+k)) (q : Test n) (x : Point n) (s : ℕ)
    (e : ∃ b : Point k → ℕ, 3 * (∑ t, b t) ≤ 3^k * s ∧
        ∀ t, ord p (join x t) ≤ ord q x + b t) :
    c * score q x * rate s ≤ ∑ t : Point k, ν t * score p (join x t) := by
  obtain ⟨b,i,j⟩ := e
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (h s b i) (score_pos _ _).le).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [mul_assoc,mul_comm (pay _),score,← pay_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (j t)) (u t)

def combine (μ : Point n → ℚ) (ν : Point n → Point k → ℚ) (u : Point (n+k)) :=
  let v := (stack n k).symm u
  μ v.1 * ν v.1 v.2

theorem combine_join (μ : Point n → ℚ) (ν : Point n → Point k → ℚ)
    (x : Point n) (t : Point k) : combine μ ν (join x t) = μ x * ν x t := by
  change combine μ ν (stack n k (x,t)) = _
  simp [combine]

theorem over_pairs (w : Point (n+k) → ℚ) :
    ∑ u, w u = ∑ x : Point n, ∑ t : Point k, w (join x t) := by
  rw [← Equiv.sum_comp (stack n k).toEquiv w,Fintype.sum_prod_type]
  rfl

theorem Budget.extend {f : Point n → Y} {μ : Point n → ℚ} (h : Budget f μ)
    (a : ∀ x, 0 ≤ μ x) (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    {ν : Point n → Point k → ℚ} (u : ∀ x : Point n, Budget (g ∘ join x) (ν x)) :
    Budget g (combine μ ν) := by
  intro z
  refine le_trans ?_ (h (read z))
  rw [sum_filter,sum_filter,over_pairs (n := n) (k := k)]
  refine sum_le_sum fun x _ => ?_
  simp_rw [combine_join]
  split_ifs with e
  · have s := mul_le_mul_of_nonneg_left (u x z) (a x)
    rw [mul_one,mul_sum, sum_filter] at s
    exact s
  have b (t : Point k) : g (join x t) ≠ z :=
    fun r => e ((old x t).symm.trans (congrArg read r))
  simp [b]

theorem Shared.lift {f : Point n → Y} (h : Shared f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    (ν : Point n → Point k → ℚ) (u : ∀ x t, 0 ≤ ν x t)
    (cap : ∀ x, Budget (g ∘ join x) (ν x))
    (cost : Point n → ℚ) (loc : ∀ x, Returns (ν x) (cost x))
    (next : ∀ μ, (∀ x, 0 ≤ μ x) → Funds μ (2^n) →
      Funds (fun x => μ x * cost x) (2^(n+k))) : Shared g := by
  obtain ⟨μ,a,b,c⟩ := h
  refine ⟨combine μ ν,fun w => mul_nonneg (a _) (u _ _),b.extend a g read old cap,?_⟩
  intro p z
  obtain ⟨q,s,v,l,j⟩ := residual (n := n) (k := k) z
  have r := mul_le_mul_of_nonneg_left (rate_anti l) (show (0:ℚ) ≤ 2^(n+k) by positivity)
  rw [rate_add,← mul_assoc] at r
  refine r.trans ((mul_le_mul_of_nonneg_right (next μ a c q v) (rate_pos _).le).trans ?_)
  rw [sum_mul,over_pairs (n := n) (k := k)]
  refine sum_le_sum fun x _ => ?_
  simp_rw [combine_join,mul_assoc]
  have e := mul_le_mul_of_nonneg_left ((loc x).lower (u x) p q x s (j x)) (a x)
  rw [mul_sum] at e
  simpa only [mul_assoc] using e

end Mettapedia.Combinatorics.WitnessRigidity.Mass
