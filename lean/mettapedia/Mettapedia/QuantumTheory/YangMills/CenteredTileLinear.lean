import Mettapedia.QuantumTheory.YangMills.CenteredTileEnergy

/-!
# Counting plaquette chords across a centered block

The linear part gains the inverse of the area of a tile even on a
restricted set of outputs. The comparison keeps all four edge errors
and trades the nonlinear part against a cubic error on the input.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)

variable {k : ℕ} {n : Axis → ℕ} [∀ i, NeZero (n i)]
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (P : Finset (Box (dilate k n))) (H : Finset (Box n))

def chordNoise (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (H : Finset (Box n)) :=
  ∑ i, ∑ x ∈ Excess.rim H, noise (rectangle k n) U V x i

omit [∀ i, NeZero (n i)] in
theorem chordNoise_nn : 0 ≤ chordNoise k n U V H :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _

private theorem controls
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) :
    ∃ d : Box n → ℝ, (∀ x ∈ H, 0 ≤ d x ∧ localBound (unit _)
      (anchor k n x) k U (d x)) ∧ ∑ x ∈ H, d x ^2 ≤ overlap k * faces U P 2 := by
  let u := fun i j (y : Box (dilate k n)) => if y ∈ P then front U y i j else 0
  have hn : ∀ i j y, 0 ≤ u i j y :=
    fun i j y => by unfold u; split <;> [exact front_nn _ _ _ _; exact le_rfl]
  let g (x : Box n) := patch k u (anchor k n x) 2
  have hg (x) : 0 ≤ g x := patch_nn _ hn _ _
  refine ⟨g, fun x hx => ⟨hg x,on_box _ _ _ ?_⟩,?_⟩
  · intro y hy i j
    have hh := le_patch hn hy i j (show (0:ℝ)<2 by norm_num)
    rw [show u i j y = front U y i j from ite_eq_left (hin x hx hy)] at hh
    exact hh
  · have hh := patch_cost k hn (show (0:ℝ)<2 by norm_num)
    simp only [Real.rpow_ofNat] at hh
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ H)
      fun x _ _ => sq_nonneg (g x)).trans (hh.trans_eq ?_)
    simp [u,ite_pow,faces,overlap]

private theorem linear_tile
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) (i j : Axis) :
    (∑ x ∈ H, tileSum (unit _) k (fun y => front U y i j)
      (anchor k n x) (i,false) (j,false)) ≤
      (∑ y ∈ P, front U y i j) / ((2*(k:ℝ)+1)^2) := by
  have ht := sum_le_sum (s := H) fun x hx => tiles_local k U _ (hin x hx) i j 0
  simp only [mul_zero,zero_add] at ht
  refine ht.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (fun x _ _ => tile_nonneg k (clip_nn U 0 P i j) _ _ _)).trans_eq ?_)
  rw [tile_mass]
  congr 1
  rw [← sum_subset (subset_univ P) (f := clipped U 0 P i j)
    (fun y _ hy => by simp [clipped,hy])]
  exact sum_congr rfl fun y hy => by simp [clipped,hy,excess,max_eq_left (front_nn _ _ _ _)]

def chordError (k : ℕ) := 16 * err k 1 * overlap k

theorem chordError_nn (k : ℕ) : 0 ≤ chordError k := by
  unfold chordError err overlap
  positivity

/-- No hypothesis on the chords, the path means or the noise. -/
theorem chord_step
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) :
    faces V H 1 ≤ faces U P 1 / (2*(k:ℝ)+1)^2 +
      16 * chordNoise k n U V H + chordError k * faces U P 2 := by
  obtain ⟨d,hd,hcost⟩ := controls U P H hin
  let f (i) (x) := noise (rectangle k n) U V x i
  let g (i) := ∑ x ∈ Excess.rim H, f i x
  have hn (i x) : 0 ≤ f i x := Real.sqrt_nonneg _
  have hh (i j) : (∑ x ∈ H, (f i x + f j (x+unit n i))) ≤ g i + g j := by
    rw [sum_add_distrib]
    refine add_le_add (sum_le_sum_of_subset_of_nonneg (show H ⊆ Excess.rim H
      from subset_union_left) (fun _ _ _ => hn _ _)) ?_
    have he : H.image (fun x => x+unit n i) ⊆ Excess.rim H := fun x hx =>
      mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))
    refine le_trans (Eq.le ?_) (sum_le_sum_of_subset_of_nonneg (f := f j)
      he (fun _ _ _ => hn _ _))
    rw [sum_image (fun _ _ _ _ h' => add_right_cancel h')]
  have he (i j) : (∑ x ∈ H, front V x i j) ≤
      (∑ y ∈ P, front U y i j) / (2*(k:ℝ)+1)^2 +
      (g i + g j + (g j + g i)) + err k 1 * (overlap k * faces U P 2) := by
    refine le_trans (sum_le_sum (s := H) fun x hx =>
      CenteredTileBound.bound (rectangle k n) U V x i j (hd x hx).1 (hd x hx).2) ?_
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
    refine add_le_add (add_le_add (linear_tile U P H hin i j)
      (add_le_add (hh i j) (hh j i))) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hcost
      (show 0 ≤ err k 1 by unfold err; positivity))
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by
      change err k (d x) = err k 1 * d x ^ 2
      unfold err
      ring
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => he i j
  rw [show faces V H 1 = ∑ i, ∑ j, ∑ x ∈ H, front V x i j by simp [faces]]
  refine h.trans_eq ?_
  change _ = _ + 16 * (∑ i, g i) + _
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div,← mul_sum,
    Axis,Fintype.card_fin,chordError,faces,pow_one]
  push_cast
  ring

omit [∀ i, NeZero (n i)] in
theorem cubic_trade (W : Field (Box n) SU2) (G : Finset (Box n)) (c : ℝ) :
    c * faces W G 2 ≤ faces W G 1 / 4 + c^2 * faces W G 3 := by
  simp only [faces,pow_one,mul_sum,sum_div,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ => ?_
  nlinarith only [mul_nonneg (front_nn W x i j) (sq_nonneg (2*c*front W x i j - 1))]

/-- The factor 1/2 leaves slack in the ternary and larger cases. -/
theorem chord_cubic (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) :
    faces V H 1 ≤ faces U P 1 / 2 + chordError k ^ 2 * faces U P 3 +
      16 * chordNoise k n U V H := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl : (4:ℝ) ≤ (2*(k:ℝ)+1)^2 := by nlinarith
  have ht := div_le_div_of_nonneg_left (faces_nn U P 1) (by norm_num) hl
  linarith only [ht,chord_step U V P H hin,cubic_trade U P (chordError k)]

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
