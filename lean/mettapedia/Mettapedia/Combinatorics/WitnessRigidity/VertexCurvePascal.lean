import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mettapedia.Combinatorics.WitnessRigidity.TriggerPeelRank

/-!
# The curve of possible interior sizes on complete and partial layers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {n k i j : ℕ} {a b x y u v t : ℝ}


/-- Take the first k layers and a fraction t of layer k. -/
def mass (n k : ℕ) (t : ℝ) : ℝ := binomialSum n k + (n.choose k : ℝ) * t

/-- Interpolate the size of the interior between the two adjacent complete layers. -/
def core (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, t => mass n k t

def On (n : ℕ) (x y : ℝ) :=
  ∃ k ≤ n, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = mass n k t ∧ y = core n k t

@[simp] theorem mass_zero (n : ℕ) (t : ℝ) : mass n 0 t = t := by
  simp [mass,binomialSum]

@[simp] theorem core_zero (n : ℕ) (t : ℝ) : core n 0 t = 0 := rfl

@[simp] theorem core_succ (n k : ℕ) (t : ℝ) : core n (k+1) t = mass n k t := rfl

theorem mass_next (n k : ℕ) : mass n k 1 = mass n (k+1) 0 := by
  simp [mass,binomialSum,sum_range_succ]

theorem core_next (n k : ℕ) : core n k 1 = core n (k+1) 0 := by
  cases k
  · simp
  exact mass_next _ _

theorem mass_top (n : ℕ) : mass n n 1 = 2^n := by
  rw [mass_next]
  simp [mass,binomialSum,Nat.sum_range_choose]

theorem mass_full (n : ℕ) : mass (n+1) n 1 = 2^(n+1) - 1 := by
  have he := mass_top (n+1)
  rw [mass_next]
  unfold mass at *
  simp only [Nat.choose_self,Nat.cast_one,mul_one,mul_zero] at *
  linarith

theorem pascal (n k : ℕ) (t : ℝ) :
    mass (n+1) k t = mass n k t + core n k t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have he := ih 1
    rw [mass_next,mass_next,core_next] at he
    rw [core_succ] at he ⊢
    unfold mass at *
    rw [Nat.choose_succ_succ',Nat.cast_add]
    linarith

theorem pascal_core (n k : ℕ) (t : ℝ) :
    core (n+1) (k+1) t = mass n k t + core n k t :=
  pascal _ _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
