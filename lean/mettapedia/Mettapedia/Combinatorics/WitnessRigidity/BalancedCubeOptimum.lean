import Mettapedia.Combinatorics.WitnessRigidity.BalancedCubeCeiling

/-!
# The same minimum schedule minimizes loss with and without normalization
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
open Finset JointTest FairCube BalanceTree RootPacking
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {k : ℕ} {d : Vertex I → I}
    {T : Vertex I → Finset (Vec I)}
variable {J : Type*} [Fintype J] {V : J → I × Vec I × Vec I} {C : ℝ}

def Normal (V : J → I × Vec I × Vec I) (C : ℝ) :=
  ∀ v, Positive v → total v = 1 → weights v = weights (flat I) →
    ∃ w, Fair w ∧ total w = 1 ∧ distance v w ≤ C * score V v

theorem Normal.forget (h : Normal V C) : Robust V C := by
  intro v hv ht hd
  obtain ⟨w,hw,_,hh⟩ := h v hv ht hd
  exact ⟨w,hw,hh⟩

variable [Nonempty I]

def loss (I : Type*) [Fintype I] [Nonempty I] :=
  2 * quota I * (size I - quota I) / size I

theorem attain (I : Type*) [Fintype I] [Nonempty I] :
    ∃ d : Vertex I → I, Fintype.card (Requests d) = Fintype.card (Window I) ∧
      Robust (request d) (quota I) ∧ Normal (request d) (loss I) := by
  obtain ⟨d,T,h⟩ := basis (fits I) (quota_pos I)
  refine ⟨d,minimum d,fun w _ _ _ => ⟨pin w,fair_noise _,h.pinned_table w⟩,?_⟩
  intro w _ ht _
  have hh : total (balance w) = total w :=
    total_eq (show weights (balance w) = weights w from preserves w)
  refine ⟨balance w,is_fair w,hh.trans ht,?_⟩
  rw [loss,div_mul_eq_mul_div,le_div_iff₀ (size_pos I),mul_comm]
  exact h.mean_table (half_bound I) w

theorem lower (h : Robust V C) (hn : Fintype.card J = Fintype.card (Window I)) :
    (quota I : ℝ) ≤ C := by
  obtain ⟨e,s,hs,hk⟩ := large (detects (correct h)) (by simp [hn]) (many I)
  obtain ⟨w,hw,ht,hd,hc,hf⟩ := hs.perturb
  obtain ⟨u,hu,hh⟩ := h w hw ht hd
  rw [score_eq] at hh
  refine le_trans (show (quota I : ℝ) ≤ s.card by exact_mod_cast quota_le I hk) ?_
  exact le_of_mul_le_mul_right ((hf u hu).trans hh) hc

theorem Normal.lower (h : Normal V C) (hn : Fintype.card J = Fintype.card (Window I)) :
    loss I ≤ C := by
  obtain ⟨e,s,hs,hk⟩ := large (detects (correct h.forget)) (by simp [hn]) (many I)
  obtain ⟨a,ha,u,hu,hp,hd⟩ := perturb_along (mark s)
  have ht := (total_eq hd).trans (flat_total _)
  obtain ⟨w,hw,ht',hc⟩ := h _ hp ht hd
  rw [score_eq,cost_scale hu ha.le,hs.cost_one,mul_one] at hc
  have hh := normalized hs.inside hu hw (ht.trans ht'.symm)
  have he : (quota I : ℝ) ≤ s.card := by exact_mod_cast quota_le I hk
  have hl := hs.small
  rw [cell_size] at hl
  have h₀ : (2 : ℝ) * s.card ≤ size I := by unfold size; exact_mod_cast hl
  have h₁ : 2 * quota I * (size I - quota I) ≤ 2 * s.card * (size I - s.card) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ size I - s.card - quota I by linarith)]
  rw [loss,div_le_iff₀ (size_pos I),mul_comm C]
  refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_right h₁ ha.le).trans (hh.trans ?_)) ha
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (size_pos I).le

end

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
