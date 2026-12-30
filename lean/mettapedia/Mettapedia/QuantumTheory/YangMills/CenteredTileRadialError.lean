import Mettapedia.QuantumTheory.YangMills.CenteredTileRadial
import Mettapedia.QuantumTheory.YangMills.CenteredTileEnergy

/-!
# Nonlinear cost of a centered step

For radial costs the product remainders can be paid at one additional
power of the chord. The noise retains its original radial price. The
constants are common to every power in [1,2] and every clipping radius.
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

variable (f : RadialCost) {k : ℕ} {n : Axis → ℕ}

def higher (x : ℝ) := x * f.val x

theorem higher_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ higher f x := mul_nonneg hx (f.nonneg hx)

theorem higher_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : higher f x ≤ higher f y :=
  mul_le_mul h (f.mono hx h) (f.nonneg hx) (hx.trans h)

private theorem split_cost {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : r ≤ a+b) : f.val r ≤ 4 * (f.val a + f.val b) := by
  rcases le_total a b with h'|h'
  · refine (f.mono hr (show r ≤ 2*b by linarith)).trans ?_
    linarith only [f.scale hb (by norm_num : (1:ℝ) ≤ 2),
      f.nonneg ha]
  · refine (f.mono hr (show r ≤ 2*a by linarith)).trans ?_
    linarith only [f.scale ha (by norm_num : (1:ℝ) ≤ 2), f.nonneg hb]

variable (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)

theorem noise_bound (x : Box n) (i : Axis) : noise (rectangle k n) U V x i ≤ 2 := by
  let q := (rectangle k n).center U (x,i)
  have he : ‖q‖ ≤ 1 := by
    change ‖mean (unit _) k U (anchor k n x) (i,false)‖ ≤ _
    rw [← mid_path]
    exact norm_mid (paths_available k) _
  have hh := (abs_le.mp (SU2WilsonAveragedKernel.abs_pairing_le (V (x,i)) q)).1
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  change SU2WilsonForwardNoise.square q _ ≤ _
  rw [SU2WilsonForwardNoise.square]
  linarith only [he,hh]

def edgePrice (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (x : Box n) (i : Axis) := f.val (noise (rectangle k n) U V x i)

theorem edgePrice_nn (x : Box n) (i : Axis) : 0 ≤ edgePrice f k n U V x i :=
  f.nonneg (Real.sqrt_nonneg _)

theorem increment_price {x : Box n} {i : Axis} {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h : dispersion k n U x i ≤ stripFactor k * d^2) :
    f.val ‖increment k n U V x i‖ ≤
      4 * (edgePrice f k n U V x i + (1+stripFactor k)^2 * higher f d) := by
  have hn : 0 ≤ noise (rectangle k n) U V x i := Real.sqrt_nonneg _
  have hs : 0 ≤ dispersion k n U x i := spread_nn _ _ _
  have h₁ : ‖increment k n U V x i‖ ≤ noise (rectangle k n) U V x i + dispersion k n U x i := by
    apply le_of_sq_le_sq _ (add_nonneg hn hs)
    nlinarith only [(inc U V x i).1,mul_nonneg hn hs]
  refine (split_cost f (norm_nonneg _) hn hs h₁).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
  have hc : 1 ≤ 1+stripFactor k := le_add_of_nonneg_right (strip_nn _)
  have hh : dispersion k n U x i ≤ (1+stripFactor k)*(d*d) := by
    linarith only [h,sq_nonneg d]
  exact ((f.mono hs hh).trans (f.scale (mul_nonneg hd hd) hc)).trans
    (mul_le_mul_of_nonneg_left (f.sublinear hd hd hd') (sq_nonneg _))

private theorem remainder_price {x : Box n} {i j : Axis} {d v : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v)
    (ha : dispersion k n U x i ≤ stripFactor k * d^2)
    (hb : dispersion k n U (x+unit n i) j ≤ stripFactor k * d^2) :
    2 * (f.weight v * v) * ‖rest k n U V x i j‖ ≤
      4 * (edgePrice f k n U V x i + edgePrice f k n U V (x+unit n i) j) +
      (4 + 6*stripFactor k)*higher f v + 6*stripFactor k*higher f d := by
  have hi (y : Box n) (l : Axis) :
      f.weight v * v * noise (rectangle k n) U V y l ^ 2 ≤
        higher f v + 2*edgePrice f k n U V y l :=
    (f.product hv (Real.sqrt_nonneg _)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (noise_bound U V _ _) (edgePrice_nn _ _ _ _ _)))
  have hh := rest_bound U V x i j
  unfold localSpread localNoise at hh
  have hw := mul_nonneg (f.positive hv) hv
  have he : ‖rest k n U V x i j‖ ≤
      noise (rectangle k n) U V x i ^2 + noise (rectangle k n) U V (x+unit n i) j ^2 +
        3*stripFactor k * d^2 := by linarith only [hh,ha,hb]
  have hs : f.weight v * v * d^2 ≤ higher f v + higher f d := f.product hv hd
  linarith only [hi x i,hi (x+unit n i) j,mul_le_mul_of_nonneg_left he hw,
    mul_le_mul_of_nonneg_left hs (strip_nn k)]

def singleFactor (k : ℕ) :=
  64*coefficient k + 4 + 128*coefficient k*(1+stripFactor k)^2 + 6*stripFactor k

theorem single_nn (k : ℕ) : 0 ≤ singleFactor k := by
  have := coefficient_pos k
  have := strip_nn k
  unfold singleFactor
  positivity

theorem ordered {x : Box n} {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hu : localBound (unit _) (anchor k n x) k U d) (i j : Axis) :
    bill f k n U V x i j ≤ singleFactor k *
      (edgePrice f k n U V x i + edgePrice f k n U V (x+unit n i) j +
        higher f (front V x i j) + higher f d) := by
  have ha := spread_le U hd hu (y := x) ⟨[],by simp,by simp [lengthVec]⟩ i
  have hb := spread_le U hd hu (y := x+unit n i) ⟨cross k (i,false), by simp [cross], by
    rw [show anchor k n (x+unit n i) = anchor k n x + vector (unit _) k (i,false)
      from (rectangle k n).step x i]
    simp [cross,lengthVec,CenteredWords.vector]⟩ j
  have hi := add_le_add (increment_price f U V hd hd' ha) (increment_price f U V hd hd' hb)
  have he := mul_le_mul_of_nonneg_left hi (coefficient_pos k).le
  have hr := remainder_price f U V hd (front_nn V x i j) ha hb
  have hn := add_nonneg (edgePrice_nn f U V x i) (edgePrice_nn f U V (x+unit n i) j)
  have hp := higher_nn f (front_nn V x i j)
  have hq := higher_nn f hd
  have he₁ : 0 ≤ singleFactor k - (64*coefficient k + 4) := by
    unfold singleFactor
    linarith only [mul_nonneg (coefficient_pos k).le (sq_nonneg (1+stripFactor k)),strip_nn k]
  have he₂ : 0 ≤ singleFactor k - (4+6*stripFactor k) := by
    unfold singleFactor
    linarith only [mul_nonneg (coefficient_pos k).le (sq_nonneg (1+stripFactor k)),
      coefficient_pos k]
  have he₃ : 0 ≤ singleFactor k - (128*coefficient k*(1+stripFactor k)^2 + 6*stripFactor k) := by
    unfold singleFactor
    linarith only [coefficient_pos k]
  unfold bill
  linarith only [he,hr,mul_nonneg he₁ hn,mul_nonneg he₂ hp,mul_nonneg he₃ hq]

def faceSum (g : ℝ → ℝ) (V : Field (Box n) SU2) (H : Finset (Box n)) :=
  ∑ i, ∑ j, ∑ x ∈ H, g (front V x i j)

theorem faceSum_nn {g : ℝ → ℝ} (hg : ∀ {x}, 0 ≤ x → 0 ≤ g x) (H : Finset (Box n)) :
    0 ≤ faceSum g V H :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hg (front_nn _ _ _ _)

variable (P : Finset (Box (dilate k n))) (H : Finset (Box n)) [∀ i, NeZero (n i)]

/-- Use a single actual face attaining each patch maximum. This gives
the same overlap factor for every nonnegative price on those maxima. -/
theorem patch_maxima {r : ℝ} (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ r) :
    ∃ d : Box n → ℝ, (∀ x ∈ H, 0 ≤ d x ∧ d x ≤ r ∧ localBound (unit _)
      (anchor k n x) k U (d x)) ∧ ∀ g : ℝ → ℝ, (∀ x, 0 ≤ x → 0 ≤ g x) →
        ∑ x ∈ H, g (d x) ≤ overlap k * faceSum g U P := by
  let S (x : Box n) := box (patchRadius k) (anchor k n x) ×ˢ (univ : Finset (Axis × Axis))
  let p (z : Box (dilate k n) × Axis × Axis) := front U z.1 z.2.1 z.2.2
  have hs (x : Box n) : (S x).Nonempty :=
    ⟨(anchor k n x,0,0),mem_product.mpr ⟨Mettapedia.Combinatorics.PolymerGas.CoverBox.center _ _,
       mem_univ _⟩⟩
  choose z hz hm using fun x => exists_max_image (S x) p (hs x)
  have hz' (x : Box n) := (mem_product.mp (hz x)).1
  refine ⟨fun x => p (z x),?_,?_⟩
  · intro x hx
    refine ⟨front_nn _ _ _ _,hu _ (hin x hx (hz' x)) _ _,on_box _ _ _ ?_⟩
    exact fun y hy i j => hm x (y,i,j) (mem_product.mpr ⟨hy,mem_univ _⟩)
  intro g hg
  let u := fun i j (y : Box (dilate k n)) => if y ∈ P then g (front U y i j) else 0
  have hn : ∀ i j y, 0 ≤ u i j y :=
    fun i j y => by unfold u; split <;> [exact hg _ (front_nn _ _ _ _); exact le_rfl]
  have hh := patch_cost k hn (n := n) (show (0:ℝ) < 1 by norm_num)
  simp only [Real.rpow_one] at hh
  refine le_trans (b := ∑ x ∈ H, patch k u (anchor k n x) 1) (sum_le_sum fun x hx => ?_)
    ((sum_le_sum_of_subset_of_nonneg (subset_univ H)
      (fun x _ _ => patch_nn k hn _ _)).trans (hh.trans_eq ?_))
  · have hh' := le_patch hn (hz' x) (z x).2.1 (z x).2.2 zero_lt_one
    simpa only [u,ite_eq_left (hin x hx (hz' x)),p] using hh'
  · simp [u,faceSum,overlap]

def paid (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (H : Finset (Box n)) :=
  ∑ i, ∑ x ∈ Excess.rim H, edgePrice f k n U V x i

omit [∀ i, NeZero (n i)] in
theorem paid_nn : 0 ≤ paid f k n U V H :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => edgePrice_nn _ _ _ _ _

def tangentSum (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (P : Finset (Box (dilate k n))) (H : Finset (Box n)) :=
  ∑ i, ∑ j, ∑ x, atSquare f k n U V P H x i j

theorem tangentSum_nn : 0 ≤ tangentSum f k n U V P H :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => spent_nn _ _ _ _

private theorem sum_ordered (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ 1) :
    (∑ i, ∑ j, ∑ x ∈ H, bill f k n U V x i j) ≤ singleFactor k *
      (8*paid f k n U V H + faceSum (higher f) V H +
        16*overlap k * faceSum (higher f) U P) := by
  obtain ⟨d,hd,hcost⟩ := patch_maxima U P H hin hu
  let g (i) := ∑ x ∈ Excess.rim H, edgePrice f k n U V x i
  have hn := edgePrice_nn f U V
  have hh (i j) : (∑ x ∈ H, (edgePrice f k n U V x i +
      edgePrice f k n U V (x+unit n i) j)) ≤ g i + g j := by
    rw [sum_add_distrib]
    refine add_le_add (sum_le_sum_of_subset_of_nonneg (show H ⊆ Excess.rim H
      from subset_union_left) (fun _ _ _ => hn _ _)) ?_
    have he : H.image (fun x => x+unit n i) ⊆ Excess.rim H := fun x hx =>
      mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))
    refine le_trans (Eq.le ?_) (sum_le_sum_of_subset_of_nonneg (f := fun x => edgePrice f k n U V x j)
      he (fun _ _ _ => hn _ _))
    rw [sum_image (fun _ _ _ _ h' => add_right_cancel h')]
  have he (i j) : (∑ x ∈ H, bill f k n U V x i j) ≤ singleFactor k *
      (g i + g j + (∑ x ∈ H, higher f (front V x i j)) +
        overlap k * faceSum (higher f) U P) := by
    refine le_trans (sum_le_sum (s := H) fun x hx =>
      ordered f U V (hd x hx).1 (hd x hx).2.1 (hd x hx).2.2 i j) ?_
    rw [← mul_sum,sum_add_distrib,sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hh i j) le_rfl)
      (hcost _ (fun _ => higher_nn f))) (single_nn _)
  have hs := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => he i j
  refine hs.trans_eq ?_
  unfold paid faceSum
  dsimp only [g]
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin]
  push_cast
  ring

/-- Only chords on the input patch are restricted. The error is one
additional power on the two fields and the radial price on the actual
noises, with no error per empty or unobserved cell. -/
theorem step (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ 1) :
    faceSum f.val V H + tangentSum f k n U V P H / 2 ≤ faceSum (scaled f k) U P +
      2 * singleFactor k * (8*paid f k n U V H + faceSum (higher f) V H +
        16*overlap k * faceSum (higher f) U P) := by
  have hs := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => balance f U V P H hk hin i j
  simp only [sum_add_distrib,← sum_div] at hs
  have he := sum_ordered f U V P H hin hu
  have hf := sum_comm (s := univ) (t := univ)
    (f := fun i j => ∑ x ∈ H, bill f k n U V x i j)
  unfold faceSum tangentSum
  unfold faceSum at he
  linarith only [hs,he,hf]

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange.Radial
