import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeWitness

/-!
# A minority cut is far from every fair table, even after an arbitrary fair shift
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable {J : Type*} [Fintype I] [Fintype J] {w : Table I} {R : Schedule I J}
variable {e : J} {s : Finset (Site I)} {a : ℝ} {u : Table I}

theorem fair_at (h : Fair w) {z v : Site I} (hv : v ∈ cell color z) :
    w v.1 v.2 = w z.1 z.2 := by
  simp only [cell,mem_filter,mem_univ,true_and] at hv
  rw [h.entries v.1 v.2,h.entries z.1 z.2]
  exact congrArg (orbit w) hv

omit [Fintype J] in
theorem far {z : Site I} (hs : s ⊆ cell color z) (hh : 2 * s.card ≤ (cell color z).card)
    (hu : Fair u) (hw : Fair w) :
    s.card * a ≤ distance (u + a • mark s) w := by
  let S := cell color z
  let f (v : Site I) := |(u + a • mark s) v.1 v.2 - w v.1 v.2|
  let d := u z.1 z.2 - w z.1 z.2
  have he : distance (u + a • mark s) w = ∑ v, f v :=
    (Fintype.sum_prod_type f).symm
  have h₀ : ∑ v ∈ S \ s, f v = ((S \ s).card : ℝ) * |d| := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro v hv
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hv
    simp [f,d,mark,hn,fair_at hu hl,fair_at hw hl]
  have h₁ : ∑ v ∈ s, f v = (s.card : ℝ) * |d+a| := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro v hv
    simp [f,d,mark,hv,fair_at hu (hs hv),fair_at hw (hs hv)]
    ring_nf
  have h₂ : (s.card : ℝ) ≤ ((S \ s).card : ℝ) := by
    rw [card_sdiff_of_subset hs]
    exact_mod_cast (show s.card ≤ (cell color z).card - s.card by omega)
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => abs_nonneg _))
  rw [← sum_sdiff (show s ⊆ S from hs),h₀,h₁]
  have h₃ : a ≤ |d| + |d+a| := by linarith [neg_le_abs d,le_abs_self (d+a)]
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (s.card : ℝ))).trans
    (by rw [mul_add];exact add_le_add_left (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)) _)

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
