import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportDiagonal

/-!
# Cancellation and rescaling of the common mass for directed prices
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


variable {X : Type*} [Fintype X] {p q w : X → ℝ} {d : X → X → ℝ} {t : ℝ}

def diag (w : X → ℝ) (z : X × X) := if z.1 = z.2 then w z.1 else 0

theorem diag_joint (h : ∀ x, 0 ≤ w x) : Joint w w (diag w) := by
  refine ⟨fun z => by unfold diag; split; exact h _; exact le_rfl,?_,?_⟩
  · intro x; simp [diag]
  intro y; simp [diag]

theorem diag_zero (w : X → ℝ) (hd : Triangle d) : cost (diag w) d = 0 := by
  apply sum_eq_zero
  rintro ⟨x,y⟩ _
  by_cases h : x = y <;> simp [diag,h,hd.1]

def rest (p w : X → ℝ) (t : ℝ) := t⁻¹ • (p - w)

omit [Fintype X] in
theorem restore (p w : X → ℝ) (ht : 0 < t) : t • rest p w t + w = p := by
  rw [rest,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,sub_add_cancel]

theorem rest_law (hp : Law p) (h : ∀ x, w x ≤ p x) (ht : 0 < t)
    (he : t = 1 - ∑ x, w x) : Law (rest p w t) := by
  refine ⟨fun x => mul_nonneg (by positivity) (sub_nonneg.mpr (h x)),?_⟩
  simp only [rest,Pi.smul_apply,smul_eq_mul,← mul_sum,Pi.sub_apply,sum_sub_distrib,
    hp.total,← he,inv_mul_cancel₀ ht.ne']

theorem cancel_value (hp : Law p) (hq : Law q) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x, w x ≤ min (p x) (q x)) (ht : 0 < t) (he : t = 1 - ∑ x, w x)
    (hd : Triangle d) : value p q d = t * value (rest p w t) (rest q w t) d := by
  have hp' := rest_law hp (fun x => (h x).trans (min_le_left _ _)) ht he
  have hq' := rest_law hq (fun x => (h x).trans (min_le_right _ _)) ht he
  apply le_antisymm
  · obtain ⟨π,hπ,he⟩ := attained hp' hq' d
    have hj := combine (scale hπ ht.le) (diag_joint hw)
    rw [restore p w ht,restore q w ht] at hj
    simpa [cost_add,cost_scale,diag_zero w hd,he] using value_le hp hq hj d
  obtain ⟨π,hπ,hc,hmin⟩ := saturate hp hq hd
  have hl (z) : (1:ℝ) * diag w z ≤ π z := by
    rcases z with ⟨x,y⟩
    by_cases hxy : x = y
    · simpa [diag,hxy,hmin] using h y
    simp [diag,hxy,hπ.nn]
  have hj := sub_joint hπ (diag_joint hw) hl
  simp only [one_smul] at hj
  have hr := value_le hp' hq' (scale hj (inv_nonneg.mpr ht.le)) d
  rw [cost_scale,cost_sub,diag_zero w hd,sub_zero,hc] at hr
  exact (le_inv_mul_iff₀ ht).mp hr

theorem identical (hp : Law p) (hd : Triangle d) : value p p d = 0 := by
  obtain ⟨π,hπ,he,h⟩ := saturate hp hp hd
  have heq : π = diag p := by
    ext ⟨x,y⟩
    by_cases hxy : x = y
    · simp [diag,hxy,h]
    have hl := hπ.row x
    rw [← sum_erase_add _ _ (mem_univ x),h x,min_self] at hl
    have hu := single_le_sum (f := fun z => π (x,z)) (fun z _ => hπ.nn _)
      (mem_erase.mpr ⟨Ne.symm hxy,mem_univ _⟩)
    simp only [diag,ite_eq_right hxy]
    exact le_antisymm (by linarith) (hπ.nn _)
  rw [← he,heq,diag_zero p hd]

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
