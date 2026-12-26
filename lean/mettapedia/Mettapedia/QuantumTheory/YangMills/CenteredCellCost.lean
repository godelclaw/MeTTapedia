import Mettapedia.QuantumTheory.YangMills.CenteredCellEnergy
import Mettapedia.QuantumTheory.YangMills.CenteredTileRestriction

/-!
# Nonlinear cost of deviations from the retained field

For every coarse mask, the distance of all eliminated links from the
copy is controlled by the fine energy in the lifted mask and the
realized cost of the normalized kernel. The powers in the estimate
count the transverse seams and internal links separately.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords CenteredTileBound CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open SU2WilsonForwardNoise (square_nonneg)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

def cellNorm (k : ℕ) (S : Mask n) (U : Field (Box (dilate k n)) SU2) (x : Box n) :=
  Real.sqrt (∑ z ∈ tile k, ∑ i, ∑ j, charge (liftMask k S) U (point k n x z) i j)

theorem cellNorm_sq (k : ℕ) (S : Mask n) (U : Field (Box (dilate k n)) SU2) :
    ∑ x, cellNorm k S U x ^ 2 = energy (liftMask k S) U := by
  rw [energy,← cells k]
  exact sum_congr rfl fun x _ => Real.sq_sqrt (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => charge_nn ..)

theorem control_cell (k : ℕ) (S : Mask n) (U : Field (Box (dilate k n)) SU2) :
    Control k U (cellNorm k S U) := by
  intro x z hz i j hj
  have he : liftMask k S (point k n x z) i j :=
    (lift_point S x hz i j).mpr fun h => (hj.ne h.2).elim
  apply Real.le_sqrt_of_sq_le
  calc
    _ = charge (liftMask k S) U (point k n x z) i j := by rw [charge,ite_eq_left he]; rfl
    _ ≤ _ := by
      refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => charge_nn ..) hz)
      refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
        charge_nn ..) (mem_univ i))
      exact single_le_sum (fun l _ => charge_nn (liftMask k S) U (point k n x z) i l) (mem_univ j)

theorem pair_square {a b d : ℝ} (hd : 0 ≤ d) (h : d ≤ a + b) :
    d^2 ≤ 2*a^2 + 2*b^2 := by nlinarith only [sq_le_sq' (by linarith : -(a+b) ≤ d) h, sq_nonneg (a-b)]

theorem square_three {a b c d t : ℝ} (hd : 0 ≤ d) (h : d ≤ a + t * (b+c)) :
    d^2 ≤ 2*a^2 + 4*t^2*(b^2+c^2) := by
  refine (pair_square hd h).trans ?_
  nlinarith only [sq_nonneg (t*(b-c))]

variable {r : Box n → Rank} {U : Field (Box (dilate k n)) SU2}

theorem Rooted.axis_cost (hr : Rooted k r U) (S : Mask n) (V : Field (Box n) SU2)
    (x : Box n) (i : Axis) :
    ∑ z ∈ tile k, gap (U (point k n x z,i)) (copy k V (point k n x z,i)) ^ 2 ≤
      (2*(k:ℝ)+1)^3 * (2 * noise (rectangle k n) U V x i ^ 2 +
        4 * linkPrice k ^ 2 * (cellNorm k S U x ^ 2 + cellNorm k S U (x+unit n i) ^ 2)) +
      (2*(k:ℝ)+1)^4 * (4 * (k:ℝ) * cellNorm k S U x)^2 := by
  let D := cellNorm k S U
  have hc := control_cell k S U
  have hd : ∀ x, 0 ≤ D x := fun _ => Real.sqrt_nonneg _
  let a := 2 * noise (rectangle k n) U V x i ^ 2 +
        4 * linkPrice k ^ 2 * (D x ^ 2 + D (x+unit n i) ^ 2)
  calc
    _ ≤ ∑ z ∈ tile k, ((if ∀ j ∈ ({i} : Finset Axis), z j = (k:ℤ) then a else 0) +
          (4 * (k:ℝ) * D x)^2) := by
      refine sum_le_sum fun z hz => ?_
      rw [copy_point V x hz]
      by_cases hi : z i = k
      · rw [ite_eq_left (by simp [hi])]
        exact le_add_of_le_of_nonneg
          (square_three (norm_nonneg _) (hr.recover hc hd V x hz i)) (sq_nonneg _)
      · have hj := (mem_tile.mp hz i).2
        rw [ite_eq_right (by simp [hi]),zero_add,replica,ite_eq_right hi]
        exact pow_le_pow_left₀ (norm_nonneg _) (hr.inside hc hd x hz i (by omega)) 2
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,seam_count,
        sum_const,nsmul_eq_mul,tile_card]
      simp [a,D]

theorem shifted_sum (f : Box n → ℝ) :
    ∑ x, ∑ i, (f x + f (x + unit n i)) = 8 * ∑ x, f x := by
  rw [sum_comm]
  have h (i : Axis) : ∑ x, f (x + unit n i) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight _) f
  simp_rw [sum_add_distrib,h]
  simp [Axis]
  ring

theorem noise_sum (V : Field (Box n) SU2) :
    ∑ x, ∑ i, noise (rectangle k n) U V x i ^ 2 = linkNoise U V univ := by
  rw [linkNoise,← univ_product_univ,sum_product]
  simp only [noise,Real.sq_sqrt (square_nonneg _ _)]

def cellPrice (k : ℕ) := 32 * linkPrice k ^ 2 + 64 * k^2 * (2*(k:ℝ)+1)

/-- The mask can be empty on the retained field, even when it has large
or noncommuting plaquettes. Noise has the exact one-link normalization. -/
theorem Rooted.mass_bound (hr : Rooted k r U) (S : Mask n) (V : Field (Box n) SU2) :
    mass U (copy k V) ≤ (2*(k:ℝ)+1)^3 *
      (2 * linkNoise U V univ + cellPrice k * energy (liftMask k S) U) := by
  rw [mass,← cells k]
  simp_rw [sum_comm (s := tile k)]
  refine (sum_le_sum fun x _ => sum_le_sum fun i _ => hr.axis_cost S V x i).trans_eq ?_
  have hd := shifted_sum (fun x => cellNorm k S U x ^ 2)
  have he : ∑ x, ∑ _ : Axis, (4*(k:ℝ) * cellNorm k S U x)^2 =
      4 * (4*(k:ℝ))^2 * energy (liftMask k S) U := by
    rw [← cellNorm_sq,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp [Axis,mul_pow,mul_assoc]
  simp only [sum_add_distrib] at hd
  simp only [sum_add_distrib, ← mul_sum, he,noise_sum]
  rw [hd,cellNorm_sq,cellPrice]
  ring

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
