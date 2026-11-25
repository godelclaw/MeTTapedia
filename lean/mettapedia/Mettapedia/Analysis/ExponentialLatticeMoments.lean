import Mettapedia.Analysis.ExponentialLattice
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exponential lattice moments from square summability

A weighted square row controls the fourth length moment of coefficient pairs
in four lattice dimensions. The estimate keeps the power of the decay radius
obtained by Cauchy–Schwarz before summing over the two offsets.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.ExponentialLattice

open Finset

theorem sum_length_kernel_half_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (P : Finset (Fin d → ℤ)) : (∑ z ∈ P, Real.exp (-δ/2 * (length z : ℝ))) ≤ (6/δ)^d := by
  simp only [neg_div]
  have ht := (summable_length_kernel (show 0 < δ/2 by positivity) d).sum_le_tsum P
    (fun k _ => Real.exp_nonneg _)
  rw [tsum_length_kernel (show 0 < δ/2 by positivity)] at ht
  apply ht.trans
  let x := Real.exp (-(δ/2))
  have hx : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : 0 < 1-x := sub_pos.mpr hx1
  have hxe : x*(1+δ/2) ≤ 1 := by
    calc
      _ ≤ x * Real.exp (δ/2) := mul_le_mul_of_nonneg_left (by
        rw [add_comm]; exact Real.add_one_le_exp _) hx.le
      _ = 1 := by dsimp only [x]; rw [← Real.exp_add]; simp
  apply pow_le_pow_left₀ (by positivity : 0 ≤ (1+x)/(1-x))
  apply (div_le_div_iff₀ hd hδ).mpr
  nlinarith only [hxe, mul_le_mul_of_nonneg_right hδ1 hd.le,
    mul_le_mul_of_nonneg_left hx1.le hδ.le]

private theorem scaled_pair_moment_sq_le {δ n : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : 0 ≤ n) :
    (δ^8 * Real.exp (-3*δ*n/8) * (2*n+8)^4)^2 ≤
      (3*8^8*40320*16^8) * δ^8 * Real.exp (-δ*n/2) := by
  have hδn : 0 ≤ δ*n := mul_nonneg hδ.le hn
  have ht : (δ*(n+1)/16)^8 ≤ 40320 * Real.exp (δ*(n+1)/16) := by
    have h := Real.pow_div_factorial_le_exp (δ*(n+1)/16) (by positivity) 8
    norm_num at h
    linarith only [h]
  have hpoly : (2*n+8)^8 ≤ (8*(n+1))^8 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hexp : Real.exp (-3*δ*n/4+δ*(n+1)/16) ≤ 3 * Real.exp (-δ*n/2) := by
    calc
      _ ≤ Real.exp (1-δ*n/2) := Real.exp_le_exp.mpr (by nlinarith only [hδn, hδ1])
      _ ≤ _ := by
        rw [show 1-δ*n/2 = 1+(-δ*n/2) by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_nonneg _)
  calc
    _ = δ^16 * Real.exp (-3*δ*n/4) * (2*n+8)^8 := by
      simp only [mul_pow, ← Real.exp_nat_mul, ← pow_mul, Nat.cast_ofNat]
      rw [show (2 : ℝ)*(-3*δ*n/8) = -3*δ*n/4 by ring]
    _ ≤ δ^16 * Real.exp (-3*δ*n/4) * (8*(n+1))^8 :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = (8^8*16^8*δ^8*Real.exp (-3*δ*n/4)) * (δ*(n+1)/16)^8 := by ring
    _ ≤ (8^8*16^8*δ^8*Real.exp (-3*δ*n/4)) * (40320*Real.exp (δ*(n+1)/16)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = (8^8*16^8*40320*δ^8)*Real.exp (-3*δ*n/4+δ*(n+1)/16) := by
      rw [Real.exp_add]; ring
    _ ≤ (8^8*16^8*40320*δ^8)*(3*Real.exp (-δ*n/2)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

/-- The fourth moment charges two derivatives, the number of placements of
a rooted factor and the number of column endpoints in that factor. -/
theorem weighted_pair_fourth_moment_le (c : (Fin 4 → ℤ) → ℂ)
    {δ A : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A)
    (hc : ∀ P : Finset (Fin 4 → ℤ),
      (∑ k ∈ P, Real.exp (δ*(length k : ℝ))*‖c k‖^2) ≤ A)
    (P Q : Finset (Fin 4 → ℤ)) :
    (∑ k ∈ P, ∑ l ∈ Q, ‖c k‖ * ‖c l‖ * Real.exp (δ*(length k+length l : ℝ)/8) *
      (2*(length k+length l : ℝ)+8)^4) ≤ 2*10^14*A/δ^8 := by
  let n (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) := (length p.1 + length p.2 : ℝ)
  let u (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) := ‖c p.1‖ * ‖c p.2‖ * Real.exp (δ*n p/2)
  let v (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) := δ^8 * Real.exp (-3*δ*n p/8) * (2*n p+8)^4
  have hu_term (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) :
      u p ^ 2 = (Real.exp (δ*(length p.1 : ℝ))*‖c p.1‖^2) *
        (Real.exp (δ*(length p.2 : ℝ))*‖c p.2‖^2) := by
    dsimp only [u, n]
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    rw [show (2 : ℝ)*(δ*((length p.1 : ℝ)+(length p.2 : ℝ))/2) =
      δ*(length p.1 : ℝ)+δ*(length p.2 : ℝ) by ring, Real.exp_add]
    ring
  have hu : (∑ p ∈ P ×ˢ Q, u p ^ 2) ≤ A^2 := by
    simp only [hu_term, sum_product, ← mul_sum, ← sum_mul, pow_two A]
    exact mul_le_mul (hc P) (hc Q) (sum_nonneg fun _ _ => by positivity) hA
  have hv_term (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) : v p ^ 2 ≤
      (3*8^8*40320*16^8)*δ^8 *
        (Real.exp (-δ/2*(length p.1 : ℝ))*Real.exp (-δ/2*(length p.2 : ℝ))) := by
    refine (scaled_pair_moment_sq_le hδ hδ1 (by dsimp [n]; positivity)).trans_eq ?_
    dsimp only [n]
    rw [← Real.exp_add]
    congr 2
    ring
  have hv : (∑ p ∈ P ×ˢ Q, v p ^ 2) ≤ (2*10^14 : ℝ)^2 := by
    calc
      _ ≤ (3*8^8*40320*16^8)*δ^8 *
          ((∑ k ∈ P, Real.exp (-δ/2*(length k : ℝ))) *
            ∑ l ∈ Q, Real.exp (-δ/2*(length l : ℝ))) := by
        simpa only [sum_product, ← mul_sum, ← sum_mul] using
          (sum_le_sum (s := P ×ˢ Q) (fun p _ => hv_term p))
      _ ≤ (3*8^8*40320*16^8)*δ^8 * ((6/δ)^4*(6/δ)^4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (sum_length_kernel_half_le hδ hδ1 P) (sum_length_kernel_half_le hδ hδ1 Q)
          (sum_nonneg fun _ _ => Real.exp_nonneg _) (by positivity)
      _ = (3*8^8*40320*16^8)*(6:ℝ)^8 := by
        rw [← pow_add, show 4+4=8 by decide, div_pow]
        field_simp
      _ ≤ _ := by norm_num
  have hcs := (sum_mul_sq_le_sq_mul_sq (P ×ˢ Q) u v).trans
    (mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have huv : (∑ p ∈ P ×ˢ Q, u p * v p) ≤ 2*10^14*A := by
    have hb : (∑ p ∈ P ×ˢ Q, u p * v p)^2 ≤ (2*10^14*A)^2 := by
      exact hcs.trans_eq (by ring)
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hb
  apply (le_div_iff₀ (pow_pos hδ _)).mpr
  rw [mul_comm]
  refine le_trans (le_of_eq (b := ∑ p ∈ P ×ˢ Q, u p * v p) ?_) huv
  rw [sum_product, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  dsimp only [u, v, n]
  have he : Real.exp (δ*((length k : ℝ)+(length l : ℝ))/8) =
      Real.exp (δ*((length k : ℝ)+(length l : ℝ))/2) *
        Real.exp (-3*δ*((length k : ℝ)+(length l : ℝ))/8) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  ring

end Mettapedia.Analysis.ExponentialLattice
