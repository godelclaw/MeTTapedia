import Mettapedia.QuantumTheory.YangMills.CenteredSeamGrid
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCenter

/-!
# A gauge-independent lower bound from all terminal plaquettes of one orientation

In every gauge, the distance from a pure gauge to a repeated copy
detects the curvature of that copy. The coefficient is face area
in two spectator coordinates times the sum of inverse perimeters.
The lower bound already holds at the finest level alone.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Seam

open CenteredConnectors CenteredWords CenteredTileBound CellGauge CellGauge.Tube
open SU2WilsonBlockPilot (SU2)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k m : ℕ}

def error (V : Field (Box n) SU2) (g : Box (grid k n m) → SU2)
    (y : Box (grid k n m)) (i : Axis) :=
  gap (g y) (copies k V m (y,i)*g (y + unit (grid k n m) i))^2

theorem error_nn (V : Field (Box n) SU2) (g : Box (grid k n m) → SU2)
    (y : Box (grid k n m)) (i : Axis) : 0 ≤ error V g y i := sq_nonneg _

theorem panel (V : Field (Box n) SU2) (g : Box (grid k n m) → SU2)
    (x : Box n) (u v : Width k m) :
    price (half k m) * front V x 0 1 ^ 2 ≤
      ∑ p ∈ range (2*half k m+1), ∑ q ∈ range (2*half k m+1),
        (error V g (sheet k m x u v p q) 0 + error V g (sheet k m x u v p q) 1) := by
  let G (p q : ℕ) := g (sheet k m x u v p q)
  rw [two_paths]
  refine (plane (half k m) G (V (x,0)) (V (x+unit n 0,1))
    (V (x,1)) (V (x+unit n 1,0))).trans_eq ?_
  simp only [sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rw [sum_comm (f := fun p q => error V g (sheet k m x u v p q) 0)]
    refine sum_congr rfl fun q hq => sum_congr rfl fun p hp => ?_
    rw [error,horizontal k m V x u v (mem_range.mp hp) (mem_range.mp hq),← right_step]
  · refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    rw [error,vertical k m V x u v (mem_range.mp hp) (mem_range.mp hq),← up_step]
    rfl

theorem paid (V : Field (Box n) SU2) (g : Box (grid k n m) → SU2) :
    (∑ y, (error V g y 0 + error V g y 1)) ≤
      mass (gauge (unit (grid k n m)) g 1) (copies k V m) := by
  refine sum_le_sum fun y _ => ?_
  have h (i : Axis) :
      gap (gauge (unit (grid k n m)) g 1 (y,i)) (copies k V m (y,i))^2 = error V g y i := by
    rw [error,← right _ _ (g (y + unit (grid k n m) i))]
    simp [CenteredWords.gauge]
  simp only [h,Axis,Fin.sum_univ_four]
  linarith only [error_nn V g y 2,error_nn V g y 3]

theorem obstruction (V : Field (Box n) SU2) (g : Box (grid k n m) → SU2) :
    ((2*(k:ℝ)+1)^m)^2 * price (half k m) * (∑ x, front V x 0 1 ^ 2) ≤
      mass (gauge (unit (grid k n m)) g 1) (copies k V m) := by
  refine le_trans ?_ ((sheets k m (fun y => error V g y 0 + error V g y 1)
    (fun y => add_nonneg (error_nn ..) (error_nn ..))).trans (paid V g))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine le_trans ?_ (sum_le_sum (s := univ) (fun u _ =>
    sum_le_sum (s := univ) (fun v _ => panel V g x u v)))
  simp only [sum_const,card_univ,Width,Fintype.card_fin,nsmul_eq_mul,side]
  push_cast
  exact le_of_eq (by ring)

theorem obstruction_log (V : Field (Box n) SU2) (g : Box (grid k n m) → SU2) :
    ((2*(k:ℝ)+1)^m)^2 * (Real.log ((half k m:ℝ)+1)/8) * (∑ x, front V x 0 1 ^ 2) ≤
      mass (gauge (unit (grid k n m)) g 1) (copies k V m) := by
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_price _) (sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)) (obstruction V g)

theorem price_depth (k m : ℕ) :
    (m:ℝ) * Real.log (2*(k:ℝ)+1) / 16 ≤ price (half k m) := by
  refine le_trans ?_ (log_price _)
  have he : (2*(k:ℝ)+1)^m = 2*(half k m:ℝ)+1 := by exact_mod_cast (side k m).symm
  have hh : (2*(k:ℝ)+1)^m ≤ ((half k m:ℝ)+1)^2 := by
    rw [he]
    nlinarith [sq_nonneg (half k m:ℝ)]
  have hw := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,Real.log_pow] at hw
  push_cast at hw
  linarith

theorem copies_one (k m : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    copies k (1 : Field (Box n) SU2) m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change copy k (copies k (1 : Field (Box n) SU2) m) = _
    rw [ih]
    funext l
    simp [copy,replica]
    rfl

theorem last_only (V : Field (Box n) SU2) (k m : ℕ) :
    Bundle k (m+1) 1 (copies k V (m+1)) (mask k n (m+1))
        (mass 1 V) (area k (m+1) * mass 1 V) ∧
    energy (mask k n (m+1)) 1 = 0 ∧ energy (mask k n (m+1)) (copies k V (m+1)) = 0 := by
  refine ⟨?_,?_,copied_energy ..⟩
  · simpa only [copies_one] using last_draw k m 1 V
  · simpa only [copies_one] using copied_energy k (m+1) (1 : Field (Box n) SU2)

open Filter

theorem unbounded (hk : 1 ≤ k) (V : Field (Box n) SU2)
    (hc : 0 < ∑ x, front V x 0 1 ^ 2) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ g : Box (grid k n m) → SU2,
      C * ((2*(k:ℝ)+1)^m)^2 * mass 1 V <
        mass (gauge (unit (grid k n m)) g 1) (copies k V m) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl := Real.log_pos (show 1 < 2*(k:ℝ)+1 by linarith)
  have hh : 0 < Real.log (2*(k:ℝ)+1) / 16 * (∑ x, front V x 0 1 ^ 2) := by positivity
  obtain ⟨l,hl'⟩ := exists_nat_gt
    (C * mass 1 V / (Real.log (2*(k:ℝ)+1) / 16 * (∑ x, front V x 0 1 ^ 2)))
  filter_upwards [eventually_ge_atTop l] with m hm g
  have hw := (div_lt_iff₀ hh).mp (hl'.trans_le (Nat.cast_le.mpr hm))
  have he : C * mass 1 V < price (half k m) * (∑ x, front V x 0 1 ^ 2) := by
    refine lt_of_lt_of_le hw ?_
    rw [← mul_assoc,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (price_depth k m) hc.le
  apply lt_of_lt_of_le _ (obstruction V g)
  rw [mul_comm C,mul_assoc,mul_assoc]
  exact mul_lt_mul_of_pos_left he (by positivity)

open SU2WilsonAveragedCenter (minusOne minusOne_ne_one)

/-- A single fixed terminal link suffices. The input in the test
history is the identity. Even allowing every fine gauge and reading
only the finest distance, no depth-independent quadratic bound
against the masked energies and actual noise is possible. -/
theorem no_quadratic (hk : 1 ≤ k) (hn : unit n 1 ≠ 0) :
    ∃ V : Field (Box n) SU2, 0 < mass 1 V ∧
      (∀ m : ℕ, Bundle k (m+1) 1 (copies k V (m+1)) (mask k n (m+1))
          (mass 1 V) (area k (m+1) * mass 1 V) ∧
        energy (mask k n (m+1)) 1 = 0 ∧ energy (mask k n (m+1)) (copies k V (m+1)) = 0) ∧
      ∀ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ g : Box (grid k n m) → SU2,
        C * ((2*(k:ℝ)+1)^m)^2 * mass 1 V <
          mass (gauge (unit (grid k n m)) g 1) (copies k V m) := by
  let V : Field (Box n) SU2 := fun l => if l = (0,0) then minusOne else 1
  have hv : V ≠ 1 := fun h => minusOne_ne_one (by simpa [V] using congrFun h (0,0))
  refine ⟨V,mass_pos hv.symm,last_only V k,unbounded hk V ?_⟩
  have hz : front V 0 0 1 = gap minusOne 1 := by
    simp [two_paths,V,hn]
  refine sum_pos' (fun _ _ => sq_nonneg _) ⟨0,mem_univ _,?_⟩
  rw [hz]
  exact sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (SU2WilsonCoordinates.quaternion_injective.ne
      minusOne_ne_one)))

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Seam
