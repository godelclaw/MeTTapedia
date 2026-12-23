import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A common law for an arbitrary collection of finite tests

A combination of losses that is strictly positive in every world
certifies infeasibility. Separate the cone of combinations from the
open positive orthant to recover a single law in the other direction.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

private theorem slope {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ t → t*a ≤ b) : a ≤ 0 := by
  by_contra! hpos
  have ht := h ((|b| + 1)/a) (by positivity)
  rw [div_mul_cancel₀ _ hpos.ne'] at ht
  linarith [le_abs_self b]

variable {X : Type*} [Fintype X]

private theorem positive_open : IsOpen {f : X → ℝ | ∀ x, 0 < f x} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun x => isOpen_lt continuous_const (continuous_apply x)

omit [Fintype X] in
private theorem positive_convex : Convex ℝ {f : X → ℝ | ∀ x, 0 < f x} := by
  intro f hf g hg a b ha hb he x
  change 0 < a * f x + b * g x
  rcases ha.eq_or_lt with h | h
  · have hb1 : b = 1 := by linarith
    simpa [← h, hb1] using hg x
  exact add_pos_of_pos_of_nonneg (mul_pos h (hf x)) (mul_nonneg hb (hg x).le)

theorem separate (C : Set (X → ℝ)) (hz : 0 ∈ C)
    (hc : Convex ℝ C)
    (hs : ∀ f ∈ C, ∀ t : ℝ, 0 ≤ t → t • f ∈ C)
    (h : ∀ f ∈ C, ∃ x, f x ≤ 0) :
    ∃ (L : (X → ℝ) →ₗ[ℝ] ℝ), 0 < L 1 ∧
      (∀ f, 0 ≤ f → 0 ≤ L f) ∧ ∀ f ∈ C, L f ≤ 0 := by
  have hd : Disjoint {f : X → ℝ | ∀ x, 0 < f x} C := by
    refine Set.disjoint_left.mpr ?_
    intro f hp hf
    obtain ⟨x, hx⟩ := h f hf
    exact (hp x).not_ge hx
  obtain ⟨F,u,hp,hn⟩ := geometric_hahn_banach_open positive_convex positive_open hc hd
  have hu := hn 0 hz
  rw [map_zero] at hu
  refine ⟨-F.toLinearMap, neg_pos.mpr ((hp 1 (fun _ => one_pos)).trans_le hu), ?_, ?_⟩
  · intro f hf
    apply neg_nonneg.mpr
    apply slope (b := u - F 1)
    intro t ht
    have hh := hp (t • f + 1) (fun x =>
      add_pos_of_nonneg_of_pos (mul_nonneg ht (hf x)) one_pos)
    rw [map_add, map_smul, smul_eq_mul] at hh
    exact le_sub_iff_add_le.mpr hh.le
  · intro f hf
    change -F f ≤ 0
    apply slope (b := -u)
    intro t ht
    have hh := hn _ (hs f hf t ht)
    rw [map_smul, smul_eq_mul] at hh
    rw [mul_neg]
    exact neg_le_neg hh

/-- The order on tests is the pointwise one. Normalize the separating
functional and read the law off the coordinate indicators. -/
theorem law_of_separation (C : Set (X → ℝ)) (hz : 0 ∈ C)
    (hc : Convex ℝ C)
    (hs : ∀ f ∈ C, ∀ t : ℝ, 0 ≤ t → t • f ∈ C)
    (h : ∀ f ∈ C, ∃ x, f x ≤ 0) :
    ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      ∀ f ∈ C, ∑ x, p x * f x ≤ 0 := by
  classical
  obtain ⟨L,h1,hp,hn⟩ := separate C hz hc hs h
  let e (x : X) := fun y => if y = x then (1:ℝ) else 0
  let p := fun x => L (e x) / L 1
  have he (f : X → ℝ) : ∑ x, p x * f x = L f / L 1 := by
    have eq : ∑ x, (f x) • e x = f := by
      ext y
      simp [Finset.sum_apply,e]
    conv => rhs; rw [← eq]
    simp only [map_sum, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul]
    unfold p
    ring
  refine ⟨p, fun x => div_nonneg (hp _ ?_) h1.le, ?_, ?_⟩
  · intro y
    simp [e]; split <;> norm_num
  · simpa [h1.ne'] using he 1
  · intro f hf
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (hn f hf) h1.le

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
