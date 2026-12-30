import Mettapedia.Analysis.RadialCost
import Mettapedia.QuantumTheory.YangMills.CenteredTileVariation

/-!
# Signed tile comparisons for general radial costs

The tests use the actual observed open square. A fine face shared between
two coarse squares permits opposite perturbations in their respective
frames. Charging both to the same face keeps the exact geometric scaling
of the value even with an arbitrary mask at each end.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical Quaternion RealInnerProductSpace BigOperators

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange.Radial

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion norm_quaternion)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open WilsonPathDispersion (Letter)
open Mettapedia.Analysis (RadialCost)

variable (f : RadialCost) {k : ℕ}

def spent (k : ℕ) (z : ℍ) (S : Array2 ℍ) :=
  total k (fun p s r => f.loss (area k • S p s r) z) / area k

theorem spent_nn (k : ℕ) (z : ℍ) (S : Array2 ℍ) : 0 ≤ spent f k z S :=
  div_nonneg (expect_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => f.loss_nonneg _ _) (area_pos _).le

theorem sample_le (z : ℍ) (S : Array2 ℍ)
    {p : Choice} (hp : p ∈ paths k) {s r : ℕ} (hs : s ∈ moves k) (hr : r ∈ moves k) :
    f.loss (area k • S p s r) z ≤ coefficient k * spent f k z S := by
  rw [coefficient,spent,mul_assoc,mul_div_cancel₀ _ (area_pos _).ne',total,card_mul_expect]
  refine le_trans (single_le_sum (f := fun i => f.loss (area k • S p s i) z)
    (fun _ _ => f.loss_nonneg _ _) hr) ?_
  refine le_trans (single_le_sum (f := fun j => ∑ i ∈ moves k, f.loss (area k • S p j i) z)
    (fun _ _ => sum_nonneg fun _ _ => f.loss_nonneg _ _) hs) ?_
  exact single_le_sum (f := fun q =>
    ∑ j ∈ moves k, ∑ i ∈ moves k, f.loss (area k • S q j i) z)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => f.loss_nonneg _ _) hp

/-- Cost per fine face, expressed in input units. -/
def scaled (k : ℕ) (x : ℝ) := f.val (area k * x) / area k ^ 2

theorem charges (k : ℕ) (z : ℍ) (S : Array2 ℍ) :
    spent f k z S =
        area k * total k (fun p s r => scaled f k ‖S p s r‖) - f.val ‖z‖ +
        2*⟪f.test z,z - 𝔼 p ∈ paths k, ∑ s ∈ moves k, ∑ r ∈ moves k, S p s r⟫ := by
  have he (p : Choice) :
      ∑ s ∈ moves k, ∑ r ∈ moves k, f.loss (area k • S p s r) z =
      area k * (area k * (∑ s ∈ moves k, ∑ r ∈ moves k, scaled f k ‖S p s r‖) -
        f.val ‖z‖ + 2*⟪f.test z,z - ∑ s ∈ moves k, ∑ r ∈ moves k, S p s r⟫) := by
    simp only [RadialCost.loss,scaled,inner_sub_right,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos (area_pos k),sum_sub_distrib,
      ← mul_sum,← sum_div,sum_const,nsmul_eq_mul,← inner_sum]
    have hm : (#(moves k):ℝ)^2 = area k := by simp [moves,area]
    simp only [← mul_assoc (↑(#(moves k)) : ℝ) (↑(#(moves k)) : ℝ),← sq,hm]
    have ha := area_pos k
    field_simp
    ring
  have ha (u : Choice → ℍ) :
      (𝔼 p ∈ paths k, ⟪f.test z,u p⟫) = ⟪f.test z,𝔼 p ∈ paths k, u p⟫ := by
    rw [expect_eq_sum_div_card,expect, ← NNRat.cast_smul_eq_nnqsmul ℝ,
      real_inner_smul_right,inner_sum]
    simp [div_eq_inv_mul]
  simp only [spent,total,he,inner_sub_right,expect_sub_distrib,expect_add_distrib,
    ← mul_expect,expect_const (paths_available k),ha]
  rw [mul_div_cancel_left₀ _ (area_pos k).ne']

variable {n : Axis → ℕ} (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (P : Finset (Box (dilate k n))) (H : Finset (Box n))

def atSquare (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (P : Finset (Box (dilate k n))) (H : Finset (Box n))
    (x : Box n) (i j : Axis) :=
  spent f k (observed V H x i j)
    (kept (unit _) k U P (anchor k n x) (i,false) (j,false))

def pairing (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (H : Finset (Box n)) (x : Box n) (i j : Axis) :=
  2*⟪f.test (observed V H x i j),square (unit n) V x (i,false) (j,false)-joint k n U x i j⟫

theorem local_eq (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (x : Box n) (i j : Axis) :
    atSquare f k n U V P H x i j =
      area k * tileSum (unit _) k (fun y => if y ∈ P then scaled f k (front U y i j) else 0)
          (anchor k n x) (j,false) (i,false) -
        f.val ‖observed V H x i j‖ + pairing f k n U V H x i j := by
  rw [atSquare,charges,total_kept U P k _ i j (scaled f k) (by simp [scaled,f.zero]),pairing]
  by_cases hx : x ∈ H
  · have he (p : Choice) (hp : p ∈ paths k) :
        ∑ s ∈ moves k, ∑ r ∈ moves k,
          kept (unit _) k U P (anchor k n x) (i,false) (j,false) p s r =
        across (unit _) k U (anchor k n x) (i,false) (j,false) p := by
      refine Eq.trans ?_ (samples _ _ _ _ _ _ _)
      refine sum_congr rfl fun s hs => sum_congr rfl fun r hr => ?_
      exact ite_eq_left (hin x hx (rectangle_in _ _ hp hs hr _ _))
    rw [expect_congr rfl he]
    simp only [observed,ite_eq_left hx,joint]
  · simp [observed,hx]

variable [∀ i, NeZero (n i)]

theorem global_eq (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) (i j : Axis) :
    (∑ x ∈ H, f.val (front V x i j)) + (∑ x, atSquare f k n U V P H x i j) =
      (∑ y ∈ P, scaled f k (front U y i j)) + ∑ x, pairing f k n U V H x i j := by
  have hh (x : Box n) :
      f.val ‖observed V H x i j‖ = if x ∈ H then f.val (front V x i j) else 0 := by
    rw [observed_norm]
    split <;> simp [f.zero]
  simp only [local_eq f U V P H hin,hh,sum_add_distrib,sum_sub_distrib,← mul_sum,tile_mass]
  rw [show (2*(k:ℝ)+1)^2 = area k from rfl, mul_div_cancel₀ _ (area_pos _).ne']
  simp
  ring

theorem sum_swap (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) (i j : Axis) :
    ∑ x, atSquare f k n U V P H x j i = ∑ x, atSquare f k n U V P H x i j := by
  have he (x : Box n) : pairing f k n U V H x j i =
      pairing f k n U V H x i j := by
    rw [pairing,pairing,observed_swap,swap_square _ _ _ (i,false) (j,false), joint_swap,
      neg_sub_neg,← neg_sub,inner_neg_right,RadialCost.test_neg,inner_neg_left,neg_neg]
  have h := global_eq f U V P H hin j i
  simp only [he,front_swap V _ i j,front_swap U _ i j] at h
  exact add_left_cancel (h.trans (global_eq f U V P H hin i j).symm)

private theorem paired {a b u v : ℍ} (z z' X : ℍ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : a*v = u*b) (hk : 1 ≤ k)
    {L R : ℝ} (ha : f.loss (area k • a) z ≤ coefficient k * L)
    (hb : f.loss (area k • b) z' ≤ coefficient k * R) :
    2*⟪f.test z',X*v⟫ - 2*⟪f.test z,u*X⟫ ≤ (L+R)/8 + 16 * coefficient k * f.val ‖X‖ := by
  let c := 8 * coefficient k
  have hc : 1 ≤ c := by
    have hh : (1:ℝ) ≤ #(paths k) := by
      exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr (paths_available k))
    have hm := mul_le_mul hh (area_large hk) (by norm_num) (zero_le_one.trans hh)
    dsimp only [c,coefficient]
    linarith
  have eq (s : ℝ) : ‖area k • b + s • (X*v)‖ = ‖area k • a - s • (-(u*X))‖ := by
    have hi : u*(area k • b + s • (X*v)) = (area k • a - s • (-(u*X)))*v := by
      rw [smul_neg,sub_neg_eq_add,mul_add,add_mul,mul_smul_comm,mul_smul_comm,
        smul_mul_assoc,smul_mul_assoc,he,mul_assoc]
    have hn := congrArg norm hi
    rwa [norm_mul,norm_mul,hu,hv,one_mul,mul_one] at hn
  have hz : ‖area k • b‖ = ‖area k • a‖ := by simpa using eq 0
  have hi := f.signed z' z (X*v) (-(u*X)) hz hc (eq c)
  rw [inner_neg_right,norm_neg,norm_mul,hu,one_mul] at hi
  apply le_of_mul_le_mul_left _ (coefficient_pos k)
  dsimp only [c] at hi
  linarith only [hi,ha,hb]

theorem shared {X : Type} [AddCommGroup X] (e : Axis → X) (U : Field X SU2) (P : Finset X)
    (x : X) (a : Letter) (i : Axis) {k : ℕ} (hk : 1 ≤ k) (z z' d : ℍ) :
    let b := (i,false)
    let y := x + vector e k b
    2*⟪f.test z',d*straight e k U (y+vector e k a) b⟫ - 2*⟪f.test z,straight e k U x b*d⟫ ≤
      (spent f k z (kept e k U P x a b) + spent f k z' (kept e k U P y a b))/8 +
      16 * coefficient k * f.val ‖d‖ := by
  let b := (i,false)
  let y := x + vector e k b
  have hz : 0 ∈ moves k := mem_range.mpr (by omega)
  exact paired f z z' d (norm_straight _ _ _ _ _) (norm_straight _ _ _ _ _)
    (shared_kept e U P x a i k) hk
    (sample_le f z (kept e k U P x a b) (offset_mem hk i)
      (show 2*k ∈ moves k from mem_range.mpr (by omega)) hz)
    (sample_le f z' (kept e k U P y a b) (origin_mem _) hz hz)

/-- The two linear contributions in one positive orientation. -/
private def first (x : Box n) (i j : Axis) :=
  2*⟪f.test (observed V H x i j),increment k n U V x i *
                              quaternion (transfer k n U (x+unit n i) j)⟫

private def second (x : Box n) (i j : Axis) :=
  2*⟪f.test (observed V H x i j),quaternion (transfer k n U x i) *
                              increment k n U V (x+unit n i) j⟫

private def slot (x : Box n) (i : Axis) := f.val ‖increment k n U V x i‖

omit [∀ i, NeZero (n i)] in
private theorem edge (hk : 1 ≤ k) (x : Box n) (i j : Axis) :
    let y := x + unit n j
    first f U V H y i j + second f U V H x j i ≤
      (atSquare f k n U V P H x i j + atSquare f k n U V P H y i j)/8 +
      16 * coefficient k * ((if y ∈ H then slot f U V y i else 0) +
                            (if x ∈ H then slot f U V y i else 0)) := by
  let y := x + unit n j
  by_cases hh : x ∈ H ∨ y ∈ H
  · have hs (x : Box n) (i : Axis) : anchor k n (x+unit n i) =
        anchor k n x + vector (unit _) k (i,false) := (rectangle k n).step _ _
    have he := shared f (unit _) U P (anchor k n x) (i,false) j hk
      (observed V H x i j) (observed V H y i j) (increment k n U V y i)
    dsimp only at he ⊢
    rw [← hs x j, ← hs (x+unit n j) i] at he
    rw [first,second,observed_swap _ _ _ i j,RadialCost.test_neg,inner_neg_left,
      mul_neg,← sub_eq_add_neg]
    refine he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by norm_num) (coefficient_pos k).le)))
    change slot f U V y i ≤ _
    have hn : 0 ≤ slot f U V y i := f.nonneg (norm_nonneg _)
    change x ∈ H ∨ x + unit n j ∈ H at hh
    unfold y at hn
    split_ifs <;> first | linarith only [hn] | tauto
  · push Not at hh
    have hy : x+unit n j ∉ H := hh.2
    dsimp only [first,second]
    simp only [observed,ite_eq_right hh.1,ite_eq_right hy,RadialCost.test_zero,inner_zero_left,
      mul_zero,add_zero]
    exact div_nonneg (add_nonneg (spent_nn _ _ _ _) (spent_nn _ _ _ _)) (by norm_num)

private theorem side (hk : 1 ≤ k) (i j : Axis) :
    (∑ x, first f U V H x i j) + (∑ x, second f U V H x j i) ≤
      (∑ x, atSquare f k n U V P H x i j)/4 +
      16 * coefficient k * ((∑ x ∈ H, slot f U V x i) +
                            (∑ x ∈ H, slot f U V (x+unit n j) i)) := by
  have he := sum_le_sum (s := univ) (fun x _ => edge f U V P H hk x i j)
  have ht (a : Box n → ℝ) : ∑ x, a (x+unit n j) = ∑ x, a x :=
    Equiv.sum_comp (Equiv.addRight (unit n j)) a
  simp only [sum_add_distrib,← sum_div,← mul_sum,
    ht (fun x => first f U V H x i j),ht (fun x => atSquare f k n U V P H x i j),
    ht (fun x => if x ∈ H then slot f U V x i else 0)] at he
  rw [← sum_filter,← sum_filter,filter_mem_eq_inter,univ_inter] at he
  linarith only [he]

def bill (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (x : Box n) (i j : Axis) :=
  16 * coefficient k * (f.val ‖increment k n U V x i‖ +
                         f.val ‖increment k n U V (x+unit n i) j‖) +
    2 * (f.weight (front V x i j) * front V x i j) * ‖rest k n U V x i j‖

omit [∀ i, NeZero (n i)] in
private theorem with_rest (x : Box n) (i j : Axis) :
    let cost (i j : Axis) := 16 * coefficient k *
      (slot f U V x i + slot f U V (x+unit n i) j)
    pairing f k n U V H x i j + (if x ∈ H then cost i j + cost j i else 0) ≤
      first f U V H x i j + second f U V H x i j +
      first f U V H x j i + second f U V H x j i +
      (if x ∈ H then bill f k n U V x i j + bill f k n U V x j i else 0) := by
  dsimp only [pairing,first,second]
  rw [identity,inner_add_right,inner_sub_right,linear,linear,inner_add_right,inner_add_right,
    observed_swap _ _ _ i j,RadialCost.test_neg,inner_neg_left,inner_neg_left]
  by_cases hx : x ∈ H
  · have hh := (real_inner_le_norm (f.test (observed V H x i j))
      (rest k n U V x i j - rest k n U V x j i)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
    rw [f.norm_test,observed_norm,ite_eq_left hx] at hh
    simp only [hx,ite_true,bill,slot,front_swap V x i j]
    linarith only [hh]
  · simp [hx,observed]

/-- Comparison for one ordered plane, including a half share of the
tangent error at all sites, even those outside the output mask. -/
theorem balance (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) (i j : Axis) :
    (∑ x ∈ H, f.val (front V x i j)) + (∑ x, atSquare f k n U V P H x i j)/2 ≤
      (∑ y ∈ P, scaled f k (front U y i j)) +
      ∑ x ∈ H, (bill f k n U V x i j + bill f k n U V x j i) := by
  have hi := side f U V P H hk i j
  have hj := side f U V P H hk j i
  rw [sum_swap _ _ _ _ _ hin i j] at hj
  have he := sum_le_sum (s := univ) fun x _ => with_rest f U V H x i j
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum] at he
  rw [sum_add_distrib]
  linarith only [global_eq f U V P H hin i j,hi,hj,he]

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange.Radial
