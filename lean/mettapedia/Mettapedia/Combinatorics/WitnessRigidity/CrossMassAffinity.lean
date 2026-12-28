import Mettapedia.Combinatorics.WitnessRigidity.CrossMassCross

/-!
# A pointwise comparison to product prices controls simultaneous splicing
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossMass
open Finset
open scoped Classical

variable {A B : Type*}

noncomputable section

variable [Fintype A] [Fintype B]
variable {M : A → B → ℝ} {E : A → B → Prop}
variable {P : A → B → ℝ} {μ : A → ℝ} {ν : B → ℝ} {q : A → B → ℝ}

structure Distribution (μ : A → ℝ) : Prop where
  pos : ∀ a, 0 ≤ μ a
  total : ∑ a, μ a = 1

structure Law (E : A → B → Prop) (P : A → B → ℝ) : Prop where
  pos : ∀ a b, 0 ≤ P a b
  supported : ∀ a b, P a b ≠ 0 → E a b

def mass (P : A → B → ℝ) := ∑ a, ∑ b, P a b

def average (P q : A → B → ℝ) := ∑ a, ∑ b, q a b * P a b

def Priced (P : A → B → ℝ) (μ : A → ℝ) (ν : B → ℝ) (q : A → B → ℝ) :=
  ∀ a b, q a b ^ 2 * P a b ≤ μ a * ν b

def root (μ : A → ℝ) (a : A) := Real.sqrt (μ a)

def amplitude (P : A → B → ℝ) (a : A) (b : B) := Real.sqrt (P a b)

theorem Distribution.unit (h : Distribution μ) : energy (root μ) = 1 := by
  simp only [energy,root,Real.sq_sqrt (h.pos _),h.total]

omit [Fintype A] [Fintype B] in
theorem Law.back (h : Law E P) : square (amplitude P) = P := by
  funext a b
  exact Real.sq_sqrt (h.pos a b)

theorem Law.affinity (h : Law E P) (hu : Distribution μ) (hv : Distribution ν) :
    eval (amplitude P) (root μ) (root ν) ^ 4 ≤ crossing E P := by
  have he := fourth_bound (amplitude P) (root μ) (root ν)
  rw [hu.unit,hv.unit,one_mul,one_pow,one_mul] at he
  have hs : ∀ a b, amplitude P a b ≠ 0 → E a b := by
    intro a b hab
    apply h.supported
    exact fun hz => hab (by simp [amplitude,hz])
  exact he.trans ((fourth_le hs).trans_eq (by rw [h.back]))

theorem Law.priced (h : Law E P) (hu : Distribution μ) (hv : Distribution ν)
    (hq : ∀ a b, 0 ≤ q a b) (hh : Priced P μ ν q) :
    average P q ^ 4 ≤ crossing E P := by
  have hn : 0 ≤ average P q :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (hq a b) (h.pos a b)
  refine le_trans (pow_le_pow_left₀ hn ?_ 4) (h.affinity hu hv)
  simp only [eval,act,mul_sum,average]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  have he := Real.sqrt_le_sqrt (hh a b)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hq _ _),Real.sqrt_mul (hu.pos _)] at he
  have hp := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (P a b))
  rw [mul_assoc,← sq,Real.sq_sqrt (h.pos _ _)] at hp
  exact hp.trans_eq (by unfold root amplitude; ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossMass
