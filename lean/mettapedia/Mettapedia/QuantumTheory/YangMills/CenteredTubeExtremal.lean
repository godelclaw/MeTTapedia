import Mettapedia.QuantumTheory.YangMills.CenteredTubePrecision
import Mettapedia.QuantumTheory.YangMills.CenteredCellTangent

/-!
# Sharpness of the cubic comparison, also at the tangent level

Change only the last retained field and keep copies of the old one
at every earlier level. A single terminal discrepancy costs exactly
its squared chord. Its copies have multiplicity equal to the face
area at each preceding level. This tests the counting norm in the
cell trees and makes no assertion about a quotient by gauge orbits.
-/

set_option autoImplicit false
noncomputable section

open Finset Filter
open scoped Classical Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords CenteredTileBound
open CenteredTileBound.Exchange (linkNoise)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion quaternion_injective norm_quaternion)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k m : ℕ}

theorem copy_noise (k : ℕ) (W V : Field (Box n) SU2) :
    linkNoise (copy k W) V univ = mass W V := by
  simp only [linkNoise,center_copy,Fintype.sum_prod_type,mass]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  have h := SU2WilsonForwardNoise.chord (quaternion (W (x,i))) (V (x,i))
  rw [norm_quaternion,one_smul,one_mul,norm_sub_rev] at h
  exact h.symm

theorem mass_pos {W V : Field (Box n) SU2} (h : W ≠ V) : 0 < mass W V := by
  obtain ⟨⟨x,i⟩,hx⟩ := Function.ne_iff.mp h
  have hg : gap (W (x,i)) (V (x,i)) ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (quaternion_injective.ne hx))
  apply sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨x,mem_univ _,sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hg⟩⟩

namespace Tube

def grid (k : ℕ) (n : Axis → ℕ) : ℕ → Axis → ℕ
  | 0 => n
  | m+1 => dilate k (grid k n m)

instance (i : Axis) : NeZero (grid k n m i) := by
  induction m with
  | zero => exact (inferInstance : NeZero (n i))
  | succ m ih =>
    change NeZero ((2*k+1) * grid k n m i)
    infer_instance

def copies (k : ℕ) (W : Field (Box n) SU2) : (m : ℕ) → Field (Box (grid k n m)) SU2
  | 0 => W
  | m+1 => copy k (copies k W m)

def mask (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] : (m : ℕ) → Mask (grid k n m)
  | 0 => fun _ _ _ => False
  | m+1 => liftMask k (mask k n m)

def area (k m : ℕ) := ∑ i ∈ range m, ((2*(k:ℝ)+1)^(i+1))^3

theorem copied_mass (k m : ℕ) (W V : Field (Box n) SU2) :
    mass (copies k W m) (copies k V m) = ((2*(k:ℝ)+1)^m)^3 * mass W V := by
  induction m with
  | zero => rw [pow_zero,one_pow,one_mul]; rfl
  | succ m ih =>
    change mass (copy k (copies k W m)) (copy k (copies k V m)) = _
    rw [scale_mass,ih,pow_succ' _ m,mul_pow,mul_assoc]

theorem copied_energy (k m : ℕ) (W : Field (Box n) SU2) :
    energy (mask k n m) (copies k W m) = 0 := by
  induction m with
  | zero => simp [mask,energy,charge]
  | succ m ih =>
    change energy (liftMask k (mask k n m)) (copy k (copies k W m)) = 0
    rw [scale_energy,ih,mul_zero]

theorem last_draw (k m : ℕ) (W V : Field (Box n) SU2) :
    Bundle k (m+1) (copies k W (m+1)) (copies k V (m+1)) (mask k n (m+1))
      (mass W V) (area k (m+1) * mass W V) := by
  induction m with
  | zero =>
    have h := Bundle.step (copy_rooted W k (fun _ => Equiv.refl _)) (Bundle.stop V)
    rw [copy_noise,scale_mass,add_zero,add_zero] at h
    simpa only [area,sum_range_one,zero_add,pow_one] using! h
  | succ m ih =>
    have h := Bundle.step (copy_rooted (copies k W (m+1)) k (fun _ => Equiv.refl _)) ih
    rw [copy_noise,show mass (copies k W (m+1)) (copies k W (m+1)) = 0 by simp [mass,gap],
      zero_add,scale_mass,copied_mass] at h
    have ha : area k (m+1+1) = ((2*(k:ℝ)+1)^3*((2*(k:ℝ)+1)^(m+1))^3) + area k (m+1) := by
      rw [area,sum_range_succ,area,add_comm,pow_succ' _ (m+1),mul_pow]
    rw [ha,add_mul,mul_assoc]
    exact h

end Tube

variable {U : ℝ → Field (Box n) SU2} {S : Mask n} {N D : ℝ}

theorem Variation.sharp (h : Variation k m U S N D) (hk : 1 ≤ k) :
    D ≤ Tube.price k * ((2*(k:ℝ)+1)^m)^3 * (curvature S U + N) := by
  obtain ⟨B,C,hb,hN,hD⟩ := h.bundle
  have he := h.smooth.energy_limit (hb 0).zero
  refine le_of_tendsto_of_tendsto' hD (tendsto_const_nhds.mul (he.add hN)) fun t => ?_
  simpa only [mul_div_assoc,add_div] using
    (div_le_div_of_nonneg_right ((hb t).sharp hk) (sq_nonneg t))

theorem Variation.direct_sharp (h : Variation k m U S N D) (hk : 1 ≤ k)
    {d σ : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ σ) :
    min (d/2) σ / (Tube.price k * ((2*(k:ℝ)+1)^m)^3) * D ≤ d/2 * curvature S U + σ * N := by
  obtain ⟨B,C,hb,hN,_⟩ := h.bundle
  have hn : 0 ≤ N := ge_of_tendsto' hN (fun t => div_nonneg (hb t).nonneg.1 (sq_nonneg _))
  have he : 0 ≤ curvature S U := ge_of_tendsto' (h.smooth.energy_limit (hb 0).zero)
    (fun t => div_nonneg (energy_nn _ _) (sq_nonneg _))
  have hw : 0 < Tube.price k * ((2*(k:ℝ)+1)^m)^3 := mul_pos (Tube.price_pos _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (h.sharp hk) (by positivity :
    0 ≤ min (d/2) σ / (Tube.price k * ((2*(k:ℝ)+1)^m)^3))).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hw.ne', mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) he)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hn)

theorem Smooth.copy (h : Smooth U) (k : ℕ) : Smooth (fun t => CellGauge.copy k (U t)) := by
  rintro ⟨x,i⟩
  simp only [CellGauge.copy,replica]
  split
  · exact h _
  · exact differentiableAt_const _

namespace Tube

def family (k m : ℕ) (U : ℝ → Field (Box n) SU2) := fun t => copies k (U t) m

theorem smooth (h : Smooth U) (k m : ℕ) : Smooth (family k m U) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.copy k

theorem kinetic_family (h : Smooth U) (k m : ℕ) :
    kinetic (family k m U) = ((2*(k:ℝ)+1)^m)^3 * kinetic U := by
  apply tendsto_nhds_unique (smooth h k m).mass_limit
  refine (h.mass_limit.const_mul _).congr' (Eventually.of_forall fun t => ?_)
  simp only [family,copied_mass,mul_div_assoc]

theorem curvature_family (h : Smooth U) (k m : ℕ) :
    curvature (mask k n m) (family k m U) = 0 := by
  have hz : ∀ x i j, mask k n m x i j → front (family k m U 0) x i j = 0 := by
    cases m with
    | zero => simp [mask]
    | succ m => exact (last_draw k m (U 0) (U 0)).zero
  apply tendsto_nhds_unique ((smooth h k m).energy_limit hz)
  simp only [family,copied_energy,zero_div,tendsto_const_nhds]

private theorem stay (h : Smooth U) (k : ℕ) :
    drift (fun t => copy k (U t)) U = 0 := by
  apply tendsto_nhds_unique (h.noise_limit (h.copy k) rfl)
  simp [copy_noise,mass,gap]

private theorem change_last (h : Smooth U) (k : ℕ) :
    drift (fun t => copy k (U t)) (fun _ => U 0) = kinetic U := by
  have hs : Smooth (fun _ => U 0) := fun _ => differentiableAt_const _
  apply tendsto_nhds_unique (hs.noise_limit (h.copy k) rfl)
  simp only [copy_noise]
  exact h.mass_limit

theorem last_variation (h : Smooth U) (k m : ℕ) :
    Variation k (m+1) (family k (m+1) U) (mask k n (m+1))
      (kinetic U) (area k (m+1) * kinetic U) := by
  induction m with
  | zero =>
    have hv := Variation.step (V := fun _ => U 0) (fun t => copy_rooted (U t) k (fun _ => Equiv.refl _))
      (h.copy k) rfl (Variation.stop (U 0))
    rw [change_last h,add_zero,add_zero] at hv
    have ha : area k 1 = ((2*(k:ℝ)+1)^1)^3 := by simp [area]
    rw [ha,← kinetic_family h k 1]
    exact hv
  | succ m ih =>
    have hv := Variation.step (fun t =>
      copy_rooted (family k (m+1) U t) k (fun _ => Equiv.refl _))
      ((smooth h k (m+1)).copy k) rfl ih
    rw [stay (smooth h k (m+1)),zero_add] at hv
    have ha : area k (m+1+1) = ((2*(k:ℝ)+1)^(m+1+1))^3 + area k (m+1) := by
      rw [area,sum_range_succ,area,add_comm]
    rw [ha,add_mul,← kinetic_family h k (m+1+1)]
    exact hv

/-- A unit left tangent at any chosen terminal link realizes the
area sum at an arbitrary background. Only the internal fields move. -/
theorem unit_witness (k m : ℕ) (V : Field (Box n) SU2) (e : Box n × Axis) :
    ∃ X, X 0 = copies k V (m+1) ∧
      Variation k (m+1) X (mask k n (m+1)) 1 (area k (m+1)) ∧
      curvature (mask k n (m+1)) X = 0 := by
  let u : Box n × Axis → SU2WilsonCoordinates.Vector :=
    fun l => if l = e then EuclideanSpace.single 0 1 else 0
  have ht : Smooth (turn V u) := fun l => (turn_deriv V u l).differentiableAt
  have he : kinetic (turn V u) = 1 := by
    rw [kinetic_turn,← Fintype.sum_prod_type (fun l => ‖u l‖^2),sum_eq_single e]
    · simp [u]
    · intro l _ hl
      simp [u,hl]
    · simp
  refine ⟨family k (m+1) (turn V u),?_,?_,curvature_family ht k (m+1)⟩
  · have h0 : turn V u 0 = V := by funext l; simp [turn]
    simp only [family,h0]
  · simpa only [he,mul_one] using last_variation ht k m

theorem area_lower (k m : ℕ) : ((2*(k:ℝ)+1)^(m+1))^3 ≤ area k (m+1) :=
  single_le_sum (f := fun i => ((2*(k:ℝ)+1)^(i+1))^3)
    (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self m))

end Tube

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
