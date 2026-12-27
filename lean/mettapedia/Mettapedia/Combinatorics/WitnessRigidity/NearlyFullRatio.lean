import Mettapedia.Combinatorics.WitnessRigidity.NearlyFullBlock

/-!
# Independent choices of the two lower bounds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
open Finset DynamicCover Profile Sum ColourBias TreeBias BranchCount Filter
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
variable {m n d e h k : ℕ} {a B γ C r q : ℝ}

universe u

variable (T : Block d e h n a B γ C) (i : ℕ)

theorem many (depth : m ≤ n) (pos : 0 < r) (test : Feasible a B r m)
    {z : ℝ} (hz : 0 ≤ z) (lt : z ≤ 3*r) (le : z ≤ 3) :
    z^(enlarge T i).size ≤ ((enlarge T i).graph.count : ℝ) := by
  rw [dimension,pow_add]
  exact (mul_le_mul (pow_le_pow_left₀ hz lt _) (pow_le_pow_left₀ hz le _)
    (by positivity) (by positivity)).trans (low T i depth pos test)

theorem ratio (depth : m ≤ n) (depth' : 2*k ≤ n)
    (pos : 0 < r) (test : Feasible a B r m) (cq : 0 ≤ C) (hq : 0 ≤ q)
    (balance : 3^d * liftFactor γ C k ^ e * q ≤ (3*r)^d) :
    Enough.{u} (enlarge T i).graph (q^h) := by
  have large := low T i depth pos test
  have count : 0 < (enlarge T i).graph.count := by
    exact_mod_cast (show (0:ℝ) < (enlarge T i).graph.count from
      (by positivity : 0 < (3*r)^(d*h) * 3^i).trans_le large)
  intro K _
  refine ⟨(enlarge T i).graph.positive K count,?_⟩
  apply (mul_le_mul_of_nonneg_right (high T i depth' cq K) (pow_nonneg hq h)).trans
  rw [mul_right_comm,← mul_pow]
  apply le_trans _ large
  rw [pow_mul (3*r)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by have := liftFactor_pos T.cost.pos cq k; positivity) balance h) (by positivity)

theorem request (apos : 0 ≤ a) (ag : a < 3/2)
    {z : ℝ} (hz : 0 ≤ z) (lt : z < 3) (B : ℝ) :
    ∃ r : ℝ, ∃ m : ℕ, 0 < r ∧ Feasible a B r m ∧ z ≤ 3*r := by
  obtain ⟨r,little,small⟩ := exists_between
    (show max (z/3) (a*(2/3)) < 1 by rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨h,room⟩ := max_lt_iff.mp little
  have pos : 0 < r := by linarith
  obtain ⟨m,hm⟩ := (feasible (B := B) pos small apos room).exists
  exact ⟨r,m,pos,hm,by linarith⟩

end Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
