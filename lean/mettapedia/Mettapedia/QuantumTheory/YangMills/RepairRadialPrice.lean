import Mettapedia.QuantumTheory.YangMills.CenteredTileRadialEnergy
import Mettapedia.QuantumTheory.YangMills.RepairFlux

/-!
# One cover price for different radial tests of a repaired Wilson field

Normalize the site cost by its value at a unit chord. The comparison
between half the squared chord and twice the chord then holds for all
the radial costs with the same constants. The normalization is removed
in the reserve so the exposed terms are the original field costs.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)
open CoverBox.Packing (Budget)
open Mettapedia.Analysis (RadialCost)

namespace Scheme

variable {k : ℕ} (D : Scheme k)

/-- Maximum linear expense of a single filling, before multiplying by
the shell threshold. -/
def linearFill (m : ℕ) := 128 * (2*(m:ℝ)+1)^4 * treeCost m

theorem linearFill_nn (m : ℕ) : 0 ≤ linearFill m := by
  unfold linearFill treeCost shellCost
  positivity

structure Prepared : Prop where
  cutoff : 8 * D.q.base ≤ (Radial.radius k)^2
  paid : 32 * 15^4 * D.T.θ < D.q.base
  fill : linearFill D.m * D.T.ε ≤ D.T.payment D.q / 2

/-- All auxiliary constants are fixed by the geometry. The stronger
linear requirements are imposed along with the quadratic ones so the
same kernel supports both estimates. -/
theorem exists_prepared (hk : 1 ≤ k) (w R m L : ℕ) (hw : 16 ≤ w) (hf : w ≤ R)
    (hm : R + 18 ≤ m) (hL : 2*m ≤ L) :
    ∃ B : Scheme k, B.Prepared ∧ B.T.inner = w ∧ B.R = R ∧ B.m = m ∧ B.T.outer = L := by
  let l := L + R + 20
  let b := min (Exchange.radius k ^ 2 / 4) (Radial.radius k ^ 2 / 8)
  have hb : 0 < b := by
    have := radius_pos k
    have := Radial.radius_pos k
    unfold b
    positivity
  let q := Budget.ofWidth b ((2*l+2 : ℕ) : ℝ) hb.le (by push_cast; linarith)
  have hq : q.base = b := rfl
  have hb' : b ≤ 1 := by
    have h := pow_le_pow_left₀ (radius_pos k).le (limits k).1 2
    exact (min_le_left _ _).trans (by linarith)
  let θ := b / (64 * 15^4)
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : θ ≤ 1 := by unfold θ; linarith
  have hpay : 32 * 15^4 * θ < q.base := by rw [hq]; unfold θ; linarith
  let a := ratio q * (θ/2)^2 / (4*5^4)
  have ha : 0 < a := by
    have := ratio_pos (show 0 < q.base from hb)
    unfold a
    positivity
  let C := 1 + shellCostSq m + 2 * linearFill m
  have hs : 0 ≤ shellCostSq m := by unfold shellCostSq; positivity
  have hC : 0 < C := by unfold C; linarith only [hs,linearFill_nn m]
  let e := min (min (θ/2) 1) (a/C)
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hc : e*C ≤ a := (le_div_iff₀ hC).mp (min_le_right _ _)
  let T : Test := ⟨w,L,by omega,θ,e,he,(min_le_left _ _).trans (min_le_left _ _)⟩
  have he₂ : shellCostSq m * e^2 ≤ a := by
    unfold C at hc
    linarith only [hc,he,mul_nonneg he.le (linearFill_nn m),
      mul_le_mul_of_nonneg_left (show e^2 ≤ e by nlinarith only [he, he']) hs]
  have he₁ : linearFill m * e ≤ a/2 := by
    unfold C at hc
    linarith only [hc,he,mul_nonneg he.le hs]
  have hpaid : 16 * 15^4 * θ^2 < q.base := by
    nlinarith only [hθ,hθ',hpay]
  have hsmall : 4*q.base ≤ (Exchange.radius k)^2 := by
    rw [hq]
    linarith only [show b ≤ _ from min_le_left _ _]
  have hunit : 0 < q.unit := div_pos hb (by positivity)
  have hd : 2*l ≤ (2*k+1)^q.h := by
    rw [show q.h = 2*l+2 from Nat.floor_natCast _]
    exact (show 2*l ≤ 2*l+2 by omega).trans
      ((Nat.lt_two_pow_self (n := 2*l+2)).le.trans (Nat.pow_le_pow_left (by omega) _))
  let B : Scheme k := ⟨T,R,m,l,q,hk,hw,hf,hm,hL,le_rfl,hpaid,hsmall,hunit,hd,he₂⟩
  have hcut : 8*q.base ≤ (Radial.radius k)^2 := by
    rw [hq]
    linarith only [show b ≤ _ from min_le_right _ _]
  exact ⟨B,⟨hcut,hpay,he₁⟩,rfl,rfl,rfl,rfl⟩

end Scheme

namespace RadialCover

variable {n : Axis → ℕ} (f : RadialCost)

theorem sandwich {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 2) :
    f.val 1 * (u^2/2) ≤ f.val u ∧ f.val u ≤ 2 * f.val 1 * u := by
  rcases le_total u 1 with h|h
  · have hl := f.sublinear zero_le_one hu h
    rw [mul_one] at hl
    have hn := f.nonneg zero_le_one
    rcases hu.eq_or_lt with he|hp
    · subst u
      simp [f.zero]
    have hi := f.scale hp.le ((one_le_div hp).mpr h)
    rw [div_mul_cancel₀ _ hp.ne'] at hi
    field_simp at hi
    constructor <;> linarith only [hi,hl,mul_nonneg hn hu,mul_nonneg hn (sq_nonneg u)]
  · have hi := f.scale zero_le_one h
    have hj := f.sublinear hu (by positivity) ((div_le_one (by linarith : 0 < u)).mpr h)
    rw [mul_one] at hi
    rw [div_mul_cancel₀ _ (by linarith : u ≠ 0)] at hj
    field_simp at hj
    have he := mul_le_mul_of_nonneg_right (show u^2 ≤ 2*u by nlinarith) (f.nonneg zero_le_one)
    constructor <;> linarith only [he,hi,hj]

def site (k : ℕ) (W : Field (Box n) SU2) (x : Box n) :=
  (∑ i, ∑ j, Radial.energy f k (front W x i j)) / f.val 1

variable [∀ i, NeZero (n i)]

def price (k : ℕ) (q : Budget) (W : Field (Box n) SU2) (H : Finset (Box n)) :=
  f.val 1 * q.reserve (2*k+1) 7 H (site f k W)

omit [∀ i, NeZero (n i)] in
theorem site_nn (k : ℕ) (W : Field (Box n) SU2) (x : Box n) :
    0 ≤ site f k W x := by
  apply div_nonneg _ (f.nonneg zero_le_one)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    (div_nonneg (f.nonneg (front_nn _ _ _ _)) (by norm_num)).trans (le_max_left _ _)

variable {f : RadialCost} (hf : 0 < f.val 1) (k : ℕ)
    (W : Field (Box n) SU2) (H : Finset (Box n))

include hf

omit [∀ i, NeZero (n i)] in
theorem recover :
    f.val 1 * ∑ x ∈ H, site f k W x = Radial.faceSum (Radial.energy f k) W H := by
  rw [Radial.faceSum,reorder,mul_sum]
  exact sum_congr rfl fun _ _ => mul_div_cancel₀ _ hf.ne'

omit [∀ i, NeZero (n i)] in
theorem small_site {x : Box n} {u : ℝ} (h : ∀ i j, front W x i j ≤ u) :
    site f k W x ≤ 32*u := by
  rw [site,div_le_iff₀ hf]
  have hi (i j) : Radial.energy f k (front W x i j) ≤ 2*f.val 1*u :=
    (Radial.energy_le f k (front_nn W x i j)).trans
      ((sandwich f (front_nn W x i j) (front_le W x i j)).2.trans
        (mul_le_mul_of_nonneg_left (h i j) (by positivity)))
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hi i j).trans_eq ?_
  simp [Axis]
  ring

omit [∀ i, NeZero (n i)] in
theorem lower_site (x : Box n) (i j : Axis) :
    (front W x i j)^2 / 4 ≤ site f k W x := by
  have hh (i j : Axis) : 0 ≤ Radial.energy f k (front W x i j) :=
    (div_nonneg (f.nonneg (front_nn _ _ _ _)) (by norm_num)).trans (le_max_left _ _)
  rw [site,le_div_iff₀ hf]
  refine le_trans (b := Radial.energy f k (front W x i j)) ?_
    ((single_le_sum (f := fun b => Radial.energy f k (front W x i b))
      (fun b _ => hh i b) (mem_univ j)).trans
      (single_le_sum (f := fun a => ∑ b, Radial.energy f k (front W x a b))
        (fun _ _ => sum_nonneg fun _ _ => hh _ _) (mem_univ i)))
  refine le_trans ?_ (le_max_left _ _)
  linarith only [(sandwich f (front_nn W x i j) (front_le W x i j)).1]

variable (q : Budget)

theorem upper : price f k q W H ≤ Radial.faceSum f.val W H := by
  have hi := mul_le_mul_of_nonneg_left (q.upper (2*k+1) 7 H (site f k W)) hf.le
  rw [recover hf] at hi
  refine hi.trans ?_
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    Radial.energy_le f k (front_nn _ _ _ _)

theorem lower (hq : q.base ≤ 1) : ratio q * Radial.faceSum f.val W H ≤ price f k q W H := by
  let v (x) := (∑ i, ∑ j, f.val (front W x i j)) / f.val 1
  have hn : 0 ≤ ratio q := div_nonneg q.nonneg (by norm_num)
  have hv (x) : 0 ≤ v x := div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    f.nonneg (front_nn _ _ _ _)) hf.le
  have hb (x) : v x ≤ 64 := by
    unfold v
    rw [div_le_iff₀ hf]
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      (sandwich f (front_nn W x i j) (front_le _ _ _ _)).2.trans
        (mul_le_mul_of_nonneg_left (front_le _ _ _ _) (by positivity))) ?_
    simp [Axis]
    linarith
  have he : ratio q * Radial.faceSum f.val W H =
      f.val 1 * ∑ x ∈ H, ratio q * v x := by
    rw [Radial.faceSum,reorder,← mul_sum,mul_left_comm]
    unfold v
    rw [← sum_div,mul_div_cancel₀ _ hf.ne']
  rw [he,price]
  refine mul_le_mul_of_nonneg_left (q.dual (2*k+1) 7 H (site f k W) (w := fun x => ratio q * v x)
    (fun x => mul_nonneg hn (hv x)) ?_ ?_) hf.le
  · intro x _
    have hr : ratio q ≤ 1/2 := by unfold ratio; linarith
    refine le_trans (mul_le_mul_of_nonneg_right hr (hv x)) ?_
    unfold v
    rw [site,← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hf.le
    simp only [mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      le_trans (le_of_eq (by ring : (1:ℝ) / 2 * f.val (front W x i j) =
        f.val (front W x i j) / 2)) (le_max_left _ _)
  · intro y
    have hc : ((H ∩ box 7 y).card:ℝ) ≤ 15^4 := by
      exact_mod_cast (card_le_card inter_subset_right).trans (CoverBox.card 7 y)
    refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x) hn).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) ?_
    unfold ratio
    linarith

end RadialCover
end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
