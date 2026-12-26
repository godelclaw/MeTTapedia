import Mettapedia.QuantumTheory.YangMills.CenteredTransverse
import Mettapedia.QuantumTheory.YangMills.CenteredCellGauge

/-!
# Sharp gain along a sequence of straight runs with additive errors

The side and the averaging law may change at each step. An input
profile independent of the axial coordinate can be lifted one step
backwards while preserving this independence. This realizes equality
in the counting estimate at every step with one compatible history.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredTransverse

open CenteredConnectors CenteredTileBound SU2CenteredBlock

structure Rule where
  k : ℕ
  weight : Choice → ℝ
  nonneg : ∀ p ∈ paths k, 0 ≤ weight p
  total : ∑ p ∈ paths k, weight p = 1

variable {n : Axis → ℕ} {i : Axis} {k : ℕ}

theorem mass_same (ν : Choice → ℝ) {z w : Site} (h : same i z w) :
    mass k i ν z = mass k i ν w := by
  refine sum_congr rfl fun p _ => ?_
  have he : same i p.1 z ↔ same i p.1 w :=
    ⟨fun a j hj => (a j hj).trans (h j hj),fun a j hj => (a j hj).trans (h j hj).symm⟩
  simp only [he]

def axial (i : Axis) (f : Box n → ℝ) := ∀ x, f (x + unit n i) = f x

variable [∀ j, NeZero (n j)]

def pull (r : Rule) (i : Axis) (f : Box n → ℝ)
    (y : Box (dilate r.k n)) : ℝ :=
  load r.k i r.weight y * f ((Equiv.ofBijective _ (point_bij (n := n) r.k)).symm y).1

theorem pull_point (r : Rule) (i : Axis) (f : Box n → ℝ) (x : Box n)
    {z : Site} (hz : z ∈ tile r.k) :
    pull r i f (point r.k n x z) = mass r.k i r.weight z * f x := by
  let e := Equiv.ofBijective _ (point_bij (n := n) r.k)
  rw [pull, at_point _ _ hz]
  change _ * f (e.symm (e (x,⟨z,hz⟩))).1 = _
  rw [Equiv.symm_apply_apply]

theorem axial.pull {f : Box n → ℝ} (hf : axial i f) (r : Rule) :
    axial i (pull r i f) := by
  intro y
  obtain ⟨⟨x,⟨z,hz⟩⟩,rfl⟩ := (point_bij (n := n) r.k).surjective y
  change CenteredTransverse.pull r i f (point r.k n x z + unit _ i) =
    CenteredTransverse.pull r i f (point r.k n x z)
  rw [pull_point r i f x hz]
  rcases (mem_tile.mp hz i).2.eq_or_lt with h|h
  · rw [CellGauge.next_cell x z i h,pull_point _ _ _ _ (CellGauge.seam_mem hz _),hf x]
    exact congrArg (· * f x) (mass_same _ (fun j hj => by simp [CellGauge.seam,hj]))
  · rw [← CellGauge.point_step, pull_point _ _ _ _ (CellGauge.in_tile hz h)]
    exact congrArg (· * f x) (mass_same _ (fun j hj => by simp [CenteredWords.basis,hj]))

theorem pull_run (r : Rule) {f : Box n → ℝ} (hf : axial i f) (x : Box n)
    {z : Site} (hz : z ∈ tile r.k) (u : ℕ) :
    pull r i f (sample r.k i x z u) = mass r.k i r.weight z * f x := by
  induction u with
  | zero => simpa [sample] using pull_point r i f x hz
  | succ u ih =>
    rw [sample, succ_nsmul, ← add_assoc, hf.pull r]
    exact ih

theorem pull_gain (r : Rule) {f : Box n → ℝ} (hf : axial i f) (x : Box n) :
    transfer r.k i r.weight (pull r i f) x = gain r.k i r.weight * f x := by
  rw [transfer,gain,collision,mul_sum,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_congr (s₂ := range (2*r.k+1))
    (g := fun _ => mass r.k i r.weight p.1 * f x) rfl
    (fun u _ => pull_run r hf x (mem_product.mp hp).1 u),sum_const,card_range,nsmul_eq_mul]
  ring

theorem pull_norm (r : Rule) (i : Axis) (f : Box n → ℝ) :
    (∑ y, (pull r i f y)^2) = gain r.k i r.weight * ∑ x, f x ^ 2 := by
  rw [← cells (n := n) r.k,mul_sum]
  have hc : ∑ z ∈ tile r.k, (mass r.k i r.weight z)^2 = gain r.k i r.weight := by
    have H := extremizer (n := n) (i := i) (k := r.k) r.weight
    rw [← cells (n := n) r.k] at H
    have he (x : Box n) :
        (∑ z ∈ tile r.k, load r.k i r.weight (point r.k n x z)^2) =
        ∑ z ∈ tile r.k, (mass r.k i r.weight z)^2 :=
      sum_congr rfl fun z hz => by rw [at_point _ _ hz]
    simp_rw [he,sum_const,card_univ,nsmul_eq_mul] at H
    exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Box n) :
      (Fintype.card (Box n) : ℝ) ≠ 0) H
  rw [← hc]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [pull_point _ _ _ _ hz,mul_pow]

/-- Most recent rule first, with one additional unit for each new
error array, including the initial input. -/
def budget (i : Axis) : List Rule → ℝ
  | [] => 1
  | r :: rs => 1 + gain r.k i r.weight * budget i rs

theorem budget_pos (i : Axis) (rs : List Rule) : 0 < budget i rs := by
  induction rs with
  | nil => exact one_pos
  | cons r rs ih =>
    exact add_pos one_pos (mul_pos (gain_pos r.nonneg r.total) ih)

/-- Exact cost of some history ending at a given array. -/
def History (i : Axis) : List Rule → (n : Axis → ℕ) → [∀ j, NeZero (n j)] →
    (Box n → ℝ) → ℝ → Prop
  | [], _, _, f, c => c = ∑ x, f x ^ 2
  | r :: rs, n, _, f, c =>
    ∃ (g : Box (dilate r.k n) → ℝ) (u : ℝ),
      History i rs (dilate r.k n) g u ∧
        c = u + ∑ x, (f x - transfer r.k i r.weight g x)^2

private theorem combine (f g : Box n → ℝ) {v u : ℝ} (hv : 0 < v)
    (hg : (∑ x, g x ^ 2) ≤ v * u) :
    (∑ x, f x ^ 2) ≤ (1+v) * (u + ∑ x, (f x - g x)^2) := by
  apply le_of_mul_le_mul_left _ hv
  calc
    _ ≤ (1+v) * ((∑ x, g x ^ 2) + v * ∑ x, (f x - g x)^2) := by
      rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
      refine sum_le_sum fun x _ => ?_
      nlinarith only [sq_nonneg ((1+v)*g x-v*f x)]
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 1+v)]

theorem History.upper {rs : List Rule} {f : Box n → ℝ} {c : ℝ}
    (h : History i rs n f c) : (∑ x, f x ^ 2) ≤ budget i rs * c := by
  induction rs generalizing n c with
  | nil =>
    rw [History] at h
    simp [h,budget]
  | cons r rs ih =>
    rw [History] at h
    obtain ⟨g,u,h,rfl⟩ := h
    rw [budget]
    refine combine _ _ (mul_pos (gain_pos r.nonneg r.total) (budget_pos i rs))
      ((operator_le r.nonneg r.total g).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih h) (gain_nn r.nonneg)

theorem realize (rs : List Rule) {f : Box n → ℝ} (hf : axial i f) :
    History i rs n (fun x => budget i rs * f x) (budget i rs * ∑ x, f x ^ 2) := by
  induction rs generalizing n with
  | nil => simp [History,budget]
  | cons r rs ih =>
    rw [History]
    refine ⟨_,_,ih (hf.pull r),?_⟩
    have he (x : Box n) :
        budget i (r :: rs) * f x -
          transfer r.k i r.weight (fun y => budget i rs * pull r i f y) x = f x := by
      have h : transfer r.k i r.weight (fun y => budget i rs * pull r i f y) x =
          budget i rs * transfer r.k i r.weight (pull r i f) x := by
        unfold transfer
        rw [mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [← mul_sum,mul_left_comm]
      rw [h,pull_gain _ hf,budget]
      ring
    simp_rw [he,pull_norm,budget]
    ring

/-- Sharp at every depth and every volume. The lower bound already
uses an input and errors independent of the chosen axial coordinate. -/
theorem history_iff (i : Axis) (rs : List Rule) (n : Axis → ℕ) [∀ j, NeZero (n j)] (C : ℝ) :
    (∀ (f : Box n → ℝ) (c : ℝ), History i rs n f c → (∑ x, f x ^ 2) ≤ C * c) ↔
      budget i rs ≤ C := by
  constructor
  · intro h
    have he := h _ _ (realize rs (show axial i (fun _ : Box n => (1:ℝ)) from fun _ => rfl))
    simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul] at he
    have hc : 0 < (Fintype.card (Box n) : ℝ) := by exact_mod_cast Fintype.card_pos
    apply le_of_mul_le_mul_left _ (mul_pos hc (budget_pos i rs))
    linarith only [he]
  · intro h f c hc
    have h0 : 0 ≤ c := nonneg_of_mul_nonneg_right
      ((sum_nonneg fun _ _ => sq_nonneg _).trans hc.upper) (budget_pos i rs)
    exact hc.upper.trans (mul_le_mul_of_nonneg_right h h0)

def product (i : Axis) (rs : List Rule) :=
  (rs.map fun r => gain r.k i r.weight).prod

theorem product_cons (i : Axis) (r : Rule) (rs : List Rule) :
    product i (r :: rs) = gain r.k i r.weight * product i rs := rfl

theorem append (i : Axis) (xs ys : List Rule) :
    budget i (xs ++ ys) = budget i xs + product i xs * (budget i ys - 1) := by
  induction xs with
  | nil => simp [product,budget]
  | cons r rs ih =>
    rw [List.cons_append,budget,ih,budget,product_cons]
    ring

/-- All prefixes in chronological order are suffixes of the stored list. -/
theorem geometric (i : Axis) (xs ys : List Rule) {B : ℝ} (hb : 1 ≤ B)
    (ht : ∀ us vs : List Rule, xs = us ++ vs → budget i (vs ++ ys) ≤ B) :
    product i xs * budget i ys ≤
      (1-B⁻¹)^xs.length * budget i (xs ++ ys) := by
  have hp : 0 < B := lt_of_lt_of_le one_pos hb
  have hn : 0 ≤ 1 - B⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hb)
  induction xs with
  | nil => simp [product]
  | cons r rs ih =>
    have hh := ih (fun us vs e => ht (r :: us) vs (by simp [e]))
    have hg := gain_nn (i := i) r.nonneg
    have hz : gain r.k i r.weight * budget i (rs ++ ys) ≤
        (1 - B⁻¹) * budget i ((r :: rs) ++ ys) := by
      have ha := ht [] (r :: rs) rfl
      rw [List.cons_append,budget] at ha ⊢
      field_simp
      linarith
    rw [product_cons,mul_assoc,List.length_cons,pow_succ,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left hh hg) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hz (pow_nonneg hn _)

end Mettapedia.QuantumTheory.YangMills.CenteredTransverse
