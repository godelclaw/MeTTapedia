import Mettapedia.QuantumTheory.YangMills.CenteredStarCritical
import Mettapedia.Analysis.CriticalLength

/-!
# Total motion under noisy updates of the eight arrows

The bound on path length is independent of the number of steps
when the sum of square roots of the errors stays bounded. This
also bounds the number of changes among a fixed set of charts
when switching requires a fixed amount of travel.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open Finset Mettapedia.Analysis.CriticalLength

namespace Mettapedia.QuantumTheory.YangMills.CenteredStar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem row_upper {k : ℕ} (hk : 1 ≤ k) {x : Index → E} (hx : ∀ i, ‖x i‖ = 1)
    (i : Index) : ‖row k x i‖ ≤ 8*common k + side k := by
  have hc := (ratio_bounds hk).1
  have hs : ‖∑ j, x j‖ ≤ 8 := (norm_sum_le _ _).trans (by simp [hx,Index])
  unfold row drift
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  simp only [norm_smul,hx,mul_one,Real.norm_eq_abs,abs_of_pos hc,Nat.abs_cast,
    abs_of_pos (show (0:ℝ) < k+1 by positivity)]
  unfold side
  linarith only [mul_le_mul_of_nonneg_left hs hc.le]

def errorScale (k : ℕ) := 10000*(8*common k + side k + 2)

private lemma current_error {k : ℕ} (hk : 1 ≤ k) {x y : Index → E} {r : Index → ℝ}
    {ε u : ℝ} (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ i, ‖y i‖ = 1)
    (hr : ∀ i, 0 ≤ r i) (hε : ε ≤ 1) (he : ∀ i, ‖r i • y i - row k x i‖ ≤ ε)
    (hs : 8*ε < Real.sqrt (square (y-x)))
    (hu : u^3 = errorScale k * Real.sqrt (square (y-x))) (i : Index) :
    ‖row k x i - r i • x i‖ ≤ k * (u^3/10000) := by
  have hc := (ratio_bounds hk).1
  have ht := side_pos k
  let R := 8*common k + side k + 1
  have hr' : r i ≤ R := by
    have hh := norm_le_norm_sub_add (r i • y i) (row k x i)
    rw [norm_smul,hy,mul_one,Real.norm_eq_abs,abs_of_nonneg (hr _)] at hh
    dsimp [R]
    linarith only [hh,hε,he i,row_upper hk hx i]
  have hi : ‖y i-x i‖ ≤ Real.sqrt (square (y-x)) := by
    apply Real.le_sqrt_of_sq_le
    exact single_le_sum (f := fun j => ‖(y-x) j‖^2) (fun j _ => sq_nonneg _) (mem_univ i)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (r i • y i) _).trans
  rw [norm_sub_rev (row k x i),← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hr _),hu]
  apply (add_le_add (he i) (mul_le_mul hr' hi (norm_nonneg _) ((hr i).trans hr'))).trans
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply le_trans _ (le_mul_of_one_le_left (by unfold errorScale; positivity) h1)
  unfold errorScale
  dsimp only [R]
  linarith only [hs, Real.sqrt_nonneg (square (y-x))]

def lengthCost (k : ℕ) := cost (errorScale k) (25*common k)

def lengthBudget (k : ℕ) :=
  lengthCost k * (primitive (critical k) (8*((side k)^4+2*k)) -
    primitive (critical k) 0)

def noiseCost (k : ℕ) := 8+lengthCost k*(16+4*(critical k).card)

/-- Errors are measured before normalization. Even with zero rows
allowed, a finite perturbed history has controlled total length. -/
theorem total_length {k N : ℕ} (hk : 1 ≤ k)
    {x : ℕ → Index → E} {r : ℕ → Index → ℝ} {ε : ℕ → ℝ}
    (hx : ∀ j ≤ N, ∀ i, ‖x j i‖ = 1) (hr : ∀ j < N, ∀ i, 0 ≤ r j i)
    (hε : ∀ j < N, ε j ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ j < N, ∀ i, ‖r j i • x (j+1) i - row k (x j) i‖ ≤ ε j) :
    ∑ j ∈ range N, Real.sqrt (square (x (j+1) - x j)) ≤
      lengthBudget k + noiseCost k * ∑ j ∈ range N, Real.sqrt (ε j) := by
  have hc := (ratio_bounds hk).1
  have hA : 1 ≤ errorScale k := by
    unfold errorScale
    linarith only [hc,side_pos k]
  have hl := length (N := N) (S := critical k) (q := fun j => energy k (x j))
    (s := fun j => Real.sqrt (square (x (j+1)-x j))) hA
    (by positivity : 0 ≤ 25*common k) hε (by
      intro j hj
      rw [Real.sq_sqrt (by unfold square; positivity)]
      exact motion k (hx j hj.le) (hx (j+1) hj) (hr j hj) (he j hj)) (by
      intro j hj hs u hu hu' heq
      exact critical_bound hk hu hu' (hx j hj.le) (hr j hj)
        (current_error hk (hx j hj.le) (hx (j+1) hj) (hr j hj) (hε j hj).2 (he j hj) hs heq))
  have hm : 0 ≤ energy k (x 0) := le_trans (by unfold square; positivity) (coercive _ _)
  have hp : 0 ≤ lengthCost k := by
    have hp : 0 < errorScale k := by linarith only [hA]
    unfold lengthCost cost
    positivity
  exact hl.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (sub_le_sub (mono _ (energy_unit k (hx N le_rfl))) (mono _ hm)) hp) _)

end Mettapedia.QuantumTheory.YangMills.CenteredStar
