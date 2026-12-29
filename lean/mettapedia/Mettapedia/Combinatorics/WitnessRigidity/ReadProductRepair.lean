import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductBounded

/-!
# Weighted Hamming distance to a record class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real Concentration
open scoped Classical BigOperators

noncomputable section

variable {I X Z : Type*} {B : I → Type*} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
variable {U : Finset I} {f : (∀ i, B i) → ℝ} {c : I → ℝ} {i : I}

variable [Fintype I] {E : Finset (∀ i, B i)} {l : ℕ} {t : ℝ}

def edits (c : I → ℝ) (x z : ∀ i, B i) := ∑ i, c i * hit (x i ≠ z i)

def repair (c : I → ℝ) (h : E.Nonempty) (x : ∀ i, B i) :=
  (exists_min_image E (edits c x) h).choose

omit [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] in
theorem repair_mem (c : I → ℝ) (h : E.Nonempty) (x : ∀ i, B i) : repair c h x ∈ E :=
  (exists_min_image E (edits c x) h).choose_spec.1

omit [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] in
theorem repair_min (c : I → ℝ) (h : E.Nonempty) (x : ∀ i, B i) {z : ∀ i, B i} (hz : z ∈ E) :
    edits c x (repair c h x) ≤ edits c x z :=
  (exists_min_image E (edits c x) h).choose_spec.2 z hz

omit [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] in
theorem edits_le (hc : ∀ i, 0 ≤ c i) (x y z : ∀ i, B i) (he : ∀ j, j ≠ i → x j = y j) :
    edits c x z - edits c y z ≤ c i := by
  rw [edits,edits,← sum_sub_distrib,sum_eq_single i]
  · have hh := hc i
    by_cases h : x i = z i <;> by_cases k : y i = z i <;> simp [h,k] <;> linarith
  · intro j _ hj
    rw [he j hj,sub_self]
  simp

omit [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] in
theorem repair_bounded (hc : ∀ i, 0 ≤ c i) (h : E.Nonempty) (ht : 0 ≤ t) :
    Bounded (fun x => -t * edits c x (repair c h x)) (fun i => t*c i) := by
  intro i x y hh
  have he := edits_le hc y x (repair c h x) (fun j hj => (hh j hj).symm)
  have hl := repair_min c h y (repair_mem c h x)
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left he ht,mul_le_mul_of_nonneg_left hl ht]

theorem repair_cost (hc : ∀ i, 0 ≤ c i) (h : E.Nonempty)
    (hl : Fintype.card (∀ i, B i) ≤ 2^l * E.card) (ht : 0 ≤ t) :
    t * (𝔼 x, edits c x (repair c h x)) ≤ l * log 2 + ∑ i, (t*c i)^2/8 := by
  have : Nonempty ↥E := nonempty_coe_sort.mpr h
  have hr : Restricted (fun z : ↥E => z.val) ((2:ℝ)^l) := by
    apply injective_restriction Subtype.val_injective
    rw [Fintype.card_coe]
    exact_mod_cast hl
  have hd := hr.price (by positivity) (fun x => -t * edits c x (repair c h x))
  have hz : 0 ≤ 𝔼 z : ↥E, -t * edits c z.val (repair c h z.val) := by
    refine expect_nonneg fun z _ => mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht) ?_
    exact (repair_min c h z.val z.property).trans_eq (by simp [edits])
  rw [Real.log_pow] at hd
  have he := (repair_bounded hc h ht).mcdiarmid
  rw [← mul_expect] at he
  linarith only [hz,hd,he]

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
