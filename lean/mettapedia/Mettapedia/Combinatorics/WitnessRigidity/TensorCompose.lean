import Mettapedia.Combinatorics.WitnessRigidity.TensorSection
import Mettapedia.Combinatorics.WitnessRigidity.MassBranch

/-!
# Conditional composition of polynomial test bounds
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset MvPolynomial
open scoped Classical
open Jet Mass

variable {n k : ℕ}

variable {Y Z : Type*}

theorem conditional {μ : Point n → ℚ} {ν : Point n → Point k → ℚ}
    {a : ℚ} {b : Point n → ℚ}
    (h : ∀ x, 0 ≤ μ x) (l : ∀ x t, 0 ≤ ν x t)
    (u : 0 ≤ a) (v : ∀ x, 0 ≤ b x)
    (outer : Funds (fun x => μ x * b x) a) (inner : ∀ x, Funds (ν x) (b x)) :
    Funds (combine μ ν) a := by
  intro p z
  obtain ⟨q,s,w,j,f⟩ := retain (n := n) (k := k) z
  have m := mul_le_mul_of_nonneg_left (rate_anti j) u
  rw [rate_add,← mul_assoc] at m
  refine m.trans ((mul_le_mul_of_nonneg_right (outer q w) (rate_pos _).le).trans ?_)
  rw [sum_mul,over_pairs (n := n) (k := k)]
  refine sum_le_sum fun x _ => ?_
  obtain ⟨r,c,e,g⟩ := f x
  have t := (mul_le_mul_of_nonneg_left (rate_anti e) (v x)).trans (inner x r c)
  have d := mul_le_mul_of_nonneg_left t (mul_nonneg (h x) (score_pos q x).le)
  rw [mul_sum] at d
  refine le_trans (le_of_eq ?_) (d.trans (sum_le_sum fun i _ => ?_))
  · ring
  rw [combine_join,mul_mul_mul_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (h x) (l x i))
  rw [score,score,score,← pay_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (g i)

theorem product {μ : Point n → ℚ} {ν : Point k → ℚ} {a b : ℚ}
    (h : ∀ x, 0 ≤ μ x) (l : ∀ t, 0 ≤ ν t) (u : 0 ≤ a) (v : 0 ≤ b)
    (s : Funds μ a) (r : Funds ν b) :
    Funds (combine μ (fun _ => ν)) (a*b) := by
  exact conditional h (fun _ => l) (mul_nonneg u v) (fun _ => v) (s.scale v) (fun _ => r)

def Supports (f : Point n → Y) (a : ℚ) : Prop :=
  ∃ μ, (∀ x, 0 ≤ μ x) ∧ Budget f μ ∧ Funds μ a

theorem Supports.refine {f : Point n → Y} {a : ℚ} (s : Supports f a)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    (b : ℚ) (u : 0 ≤ a) (v : 0 ≤ b)
    (h : ∀ x, Supports (g ∘ join x) b) : Supports g (a*b) := by
  obtain ⟨μ,p,t,r⟩ := s
  choose ν l d e using h
  exact ⟨combine μ ν,fun w => mul_nonneg (p _) (l _ _),t.extend p g read old d,
    conditional p l (mul_nonneg u v) (fun _ => v) (r.scale v) e⟩

theorem compose {f : Point n → Y} (s : Shared f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    (h : ∀ x, Shared (g ∘ join x)) : Shared g := by
  change Supports g (2^(n+k))
  rw [pow_add]
  exact Supports.refine s g read old (2^k) (by positivity) (by positivity) h

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
