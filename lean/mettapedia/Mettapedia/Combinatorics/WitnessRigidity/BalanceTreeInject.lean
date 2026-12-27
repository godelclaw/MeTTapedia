import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeCount

/-!
# The lower bound holds with an arbitrary decoder and known disagreement probabilities
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {w : Table I}
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Table I →ₗ[ℝ] E}

def weights : Table I →ₗ[ℝ] (Vec I → ℝ) where
  toFun := weight
  map_add' w u := by ext; simp [weight,sum_add_distrib]
  map_smul' c w := by ext; simp [weight,mul_sum]

def flat (I : Type*) [Fintype I] : Table I := fun _ _ => 1 / size I / size I

def Positive (w : Table I) := ∀ x y, 0 < w x y

theorem flat_pos (I : Type*) [Fintype I] : Positive (flat I) := by
  intro x y
  have := size_pos I
  unfold flat
  positivity

theorem flat_fair (I : Type*) [Fintype I] : Fair (flat I) :=
  fair_iff.mpr fun _ _ _ => rfl

theorem flat_total (I : Type*) [Fintype I] : total (flat I) = 1 := by
  have hp := size_pos I
  simp only [total,flat,sum_const,card_univ,nsmul_eq_mul,← show
    size I = (Fintype.card (Vec I) : ℝ) from rfl]
  rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']

def Detects (L : Table I →ₗ[ℝ] E) :=
  ∀ w, Positive w → total w = 1 → weights w = weights (flat I) →
    L w = L (flat I) → Fair w

theorem perturb (w : Table I) : ∃ t : ℝ, 0 < t ∧ Positive (flat I + t • w) := by
  obtain ⟨⟨a,b⟩,_,hh⟩ := exists_max_image (univ : Finset (Vec I × Vec I))
    (fun z => |w z.1 z.2|) univ_nonempty
  have hm : 0 < 1 + |w a b| := by positivity
  have hp := flat_pos I a b
  let t := flat I a b / (1 + |w a b|)
  have ht : 0 < t := div_pos hp hm
  refine ⟨t,ht,fun x y => ?_⟩
  have he : t * (1 + |w a b|) = flat I a b := div_mul_cancel₀ _ hm.ne'
  have hu : -w x y ≤ |w a b| :=
    (neg_le_abs (w x y)).trans (hh (x,y) (mem_univ _))
  change 0 < flat I a b + t * w x y
  nlinarith [mul_le_mul_of_nonneg_left hu ht.le]

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
