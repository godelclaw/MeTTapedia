import Mettapedia.Analysis.RadialCostComparison
import Mettapedia.QuantumTheory.YangMills.CenteredTileRadialError

/-!
# Paying one extra power with the signed loss

The fine cost may exceed the scaled coarse cost. A part of this surplus
and of the comparison at shared samples supplies the higher power that
controls the nonlinear products. For homogeneous powers the surplus is
exactly zero, so the geometric rate is retained.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical Quaternion BigOperators

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange.Radial

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open Mettapedia.Analysis (RadialCost)

variable {f g : RadialCost} {k : ℕ} {n : Axis → ℕ} {r d : ℝ}

def surplus (f g : RadialCost) (k : ℕ) (r u : ℝ) := r*g.val u - scaled f k u

theorem surplus_nn (T : f.Comparison g (area k) r) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ surplus f g k r u := by
  rw [surplus,sub_nonneg,scaled,div_le_iff₀ (pow_pos (area_pos k) _),mul_comm (r*g.val u)]
  exact T.dominate hu

private theorem point (T : f.Comparison g (area k) r) (z w : ℍ) (hw : ‖w‖ ≤ d) :
    r*(area k * higher g ‖w‖) ≤ 8*higher f ‖z‖/area k ^ 2 +
      256*d*(f.loss (area k • w) z / area k + area k * surplus f g k r ‖w‖) := by
  have ha := area_pos k
  have hh := T.sample z w hw
  unfold higher surplus scaled
  field_simp
  field_simp at hh
  simp only [mul_comm (area k) ‖w‖] at hh ⊢
  linarith only [hh]

theorem samples_price (T : f.Comparison g (area k) r) (z : ℍ) (S : Array2 ℍ)
    (hu : ∀ p ∈ paths k, ∀ s ∈ moves k, ∀ l ∈ moves k, ‖S p s l‖ ≤ d) :
    r*(area k * total k (fun p s l => higher g ‖S p s l‖)) ≤
      8*higher f ‖z‖/area k + 256*d*(spent f k z S +
        area k * total k (fun p s l => surplus f g k r ‖S p s l‖)) := by
  have ha := area_pos k
  have he : (∑ _s ∈ moves k, ∑ _l ∈ moves k, 8*higher f ‖z‖/area k^2) =
      8*higher f ‖z‖/area k := by
    simp only [sum_const,nsmul_eq_mul,moves,card_range]
    push_cast
    unfold area
    field_simp
  simp only [← mul_sum,← sum_div] at he
  have hi := expect_le_expect (s := paths k) (fun p hp =>
    sum_le_sum (s := moves k) fun s hs => sum_le_sum (s := moves k) fun l hl =>
      point T z (S p s l) (hu p hp s hs l hl))
  simp only [← mul_sum,sum_add_distrib,he,← sum_div,← mul_expect,expect_add_distrib,
    expect_const (paths_available k)] at hi
  simp only [spent,total]
  simpa only [div_eq_mul_inv,← expect_mul] using hi

variable (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (P : Finset (Box (dilate k n))) (H : Finset (Box n)) [∀ i, NeZero (n i)]

theorem plane (T : f.Comparison g (area k) r) (hd : 0 ≤ d)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ d) (i j : Axis) :
    r * (∑ y ∈ P, higher g (front U y i j)) ≤
      8 / area k * (∑ x ∈ H, higher f (front V x i j)) +
      256*d * ((∑ x, atSquare f k n U V P H x i j) +
        ∑ y ∈ P, surplus f g k r (front U y i j)) := by
  have hh (x : Box n) := samples_price T (observed V H x i j)
    (kept (unit _) k U P (anchor k n x) (i,false) (j,false)) (d := d) (by
      intro p hp s hs l hl
      rw [kept]
      split
      · next h => rw [sample_norm _ _ _ _ _ _ _ _ (mem_range.mp hl)]; exact hu _ h _ _
      · rwa [norm_zero])
  have he := sum_le_sum (s := univ) (fun x _ => hh x)
  have hz : higher g 0 = 0 := by simp [higher]
  have hs : surplus f g k r 0 = 0 := by simp [surplus,scaled,f.zero,g.zero]
  have ho (x) : higher f ‖observed V H x i j‖ =
      if x ∈ H then higher f (front V x i j) else 0 := by
    rw [observed_norm]
    split <;> simp [higher]
  simp only [total_kept U P k _ i j _ hz,total_kept U P k _ i j _ hs,
    ← mul_sum,tile_mass,← sum_div,sum_add_distrib,ho] at he
  rw [show (2*(k:ℝ)+1)^2 = area k from rfl,mul_div_cancel₀ _ (area_pos _).ne',
    mul_div_cancel₀ _ (area_pos _).ne'] at he
  simpa [atSquare,div_mul_eq_mul_div] using he

theorem correction_price (T : f.Comparison g (area k) r) (hd : 0 ≤ d)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ d) :
    r * faceSum (higher g) U P ≤ 8 / area k * faceSum (higher f) V H +
      256*d * (tangentSum f k n U V P H + faceSum (surplus f g k r) U P) := by
  have hs := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => plane U V P H T hd hu i j
  simpa only [← mul_sum,sum_add_distrib,faceSum,tangentSum] using hs

def majorant (k : ℕ) := 64*(1+overlap k)*(1+singleFactor k)

def adjust (k : ℕ) := 128 * majorant k

def radius (k : ℕ) := 1 / (2^22 * area k * majorant k)

theorem majorant_least (k : ℕ) : 64 ≤ majorant k := by
  have hn : 0 ≤ overlap k := by unfold overlap; positivity
  unfold majorant
  linarith only [hn,single_nn k,mul_nonneg hn (single_nn k)]

theorem radius_pos (k : ℕ) : 0 < radius k := by
  have hh := area_pos k
  have hm : 0 < majorant k := by linarith only [majorant_least k]
  unfold radius
  positivity

theorem radius_small (hk : 1 ≤ k) : radius k ≤ 1 := by
  rw [radius,div_le_iff₀ (by
    have := area_pos k
    have : 0 < majorant k := by linarith only [majorant_least k]
    positivity)]
  linarith only [mul_le_mul (area_large hk) (majorant_least k) (by norm_num)
    (area_pos _).le]

private theorem absorbed {h B r d : ℝ} (hh : 9 ≤ h) (hb : 64 ≤ B)
    (hr : 0 < r) (hs : 3 ≤ h*r) (hd : d ≤ 1/(2^22*h*B)) :
    let a := 128*B + (B+1)/r
    a * (8/h) ≤ 128*B - B - 1 ∧ a * (256*d) ≤ 1/4 := by
  have hh' : 0 < h := by linarith
  have hb' : 0 < B := by linarith
  have hn : 0 ≤ 128*B + (B+1)/r := by positivity
  constructor
  · have h₁ : 8/h ≤ 8/9 := by rw [div_le_div_iff₀ hh' (by norm_num)]; linarith
    have h₂ : (B+1)/r * (8/h) ≤ (B+1)*(8/3) := by
      field_simp
      linarith only [hs]
    linarith only [mul_le_mul_of_nonneg_left h₁ hb'.le,h₂,hb]
  · refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
      (by norm_num : (0:ℝ) ≤ 256)) hn) ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hb'.le hr.le),
      mul_le_mul_of_nonneg_right hs hb'.le,hb]

theorem dominated (hk : 1 ≤ k) (r : ℝ)
    (hcost : ∀ {x}, 0 ≤ x → f.val x ≤ 2*g.val x)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ 1) :
    faceSum f.val V H + tangentSum f k n U V P H / 2 + faceSum (surplus f g k r) U P ≤
      r * faceSum g.val U P + majorant k *
        (paid f k n U V H + faceSum (higher f) V H + faceSum (higher g) U P) := by
  have hl : faceSum (higher f) U P ≤ 2 * faceSum (higher g) U P := by
    simp only [faceSum,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ => ?_
    have hp := front_nn U x i j
    rw [higher,higher]
    linarith only [mul_le_mul_of_nonneg_left (hcost hp) hp]
  have he : faceSum (surplus f g k r) U P =
      r * faceSum g.val U P - faceSum (scaled f k) U P := by
    simp only [surplus,faceSum,sum_sub_distrib,← mul_sum]
  have hn : 0 ≤ overlap k := by unfold overlap; positivity
  have ha : 16*singleFactor k ≤ majorant k := by
    unfold majorant
    linarith only [hn,single_nn k,mul_nonneg hn (single_nn k)]
  have hb : 64*overlap k*singleFactor k ≤ majorant k := by
    unfold majorant
    linarith only [hn,single_nn k]
  have hc : 2*singleFactor k ≤ majorant k := by linarith only [ha,single_nn k]
  rw [he]
  linarith only [step f U V P H hk hin hu,
    mul_le_mul_of_nonneg_left hl (mul_nonneg hn (single_nn k)),
    mul_le_mul_of_nonneg_right ha (paid_nn f U V H),
    mul_le_mul_of_nonneg_right hb (faceSum_nn U (higher_nn g) P),
    mul_le_mul_of_nonneg_right hc (faceSum_nn V (higher_nn f) H)]

/-- The extra power on the original input has coefficient one even
when the geometric multiplier r is small. -/
theorem reserve (hk : 1 ≤ k) (T : f.Comparison g (area k) r) (hr : 3 ≤ area k * r)
    (hcost : ∀ {x}, 0 ≤ x → f.val x ≤ 2*g.val x)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ radius k) :
    faceSum f.val V H - adjust k * faceSum (higher f) V H +
        faceSum (higher f) V H + faceSum (higher g) U P +
        tangentSum f k n U V P H / 4 + faceSum (surplus f g k r) U P / 2 ≤
      r * (faceSum g.val U P - adjust k * faceSum (higher g) U P) +
        majorant k * paid f k n U V H := by
  let a := adjust k + (majorant k+1)/r
  have ha : 0 ≤ a := by
    have := T.rate
    have : 0 < majorant k := by linarith only [majorant_least k]
    unfold a adjust
    positivity
  have he : a*r = adjust k*r + (majorant k+1) := by
    unfold a
    rw [add_mul,div_mul_cancel₀ _ T.rate.ne']
  have hi := dominated U V P H hk r hcost hin (fun y hy i j =>
    (hu y hy i j).trans (radius_small hk))
  have hj := mul_le_mul_of_nonneg_left (correction_price U V P H T (radius_pos k).le hu) ha
  have hs : 0 ≤ faceSum (surplus f g k r) U P := faceSum_nn U (surplus_nn T) P
  have hx := tangentSum_nn f U V P H
  have hy : 0 ≤ faceSum (higher f) V H := faceSum_nn V (higher_nn f) H
  obtain ⟨hl,hm⟩ := absorbed (area_large hk) (majorant_least k) T.rate hr
    (le_refl (radius k))
  change a * (8 / area k) ≤ adjust k - majorant k - 1 at hl
  change a * (256 * radius k) ≤ 1/4 at hm
  rw [← mul_assoc,he] at hj
  linarith only [hi,hj,mul_le_mul_of_nonneg_right hl hy,
    mul_le_mul_of_nonneg_right hm (add_nonneg hx hs),hs]

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange.Radial
