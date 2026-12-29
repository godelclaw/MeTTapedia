import Mettapedia.Combinatorics.WitnessRigidity.LabelSymmetrize

/-!
# Exact finite minimax for every permutation-invariant collection of columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y L : Type*} [Fintype Y] {g : Y → L} {S T : Finset Y}

open CrossMass

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {h : Ω → Y → L}

def loss (μ : Ω → ℝ) (h : Ω → Y → L) (S : Finset Y) :=
  ∑ w, μ w * failures h S w

def risk (f : Y → L) (S : Finset Y) := (riskCount f S : ℝ) / Fintype.card (Perm Y)

def shuffle (_σ : Perm Y) := (Fintype.card (Perm Y) : ℝ)⁻¹

theorem shuffle_law : Distribution (shuffle (Y := Y)) := by
  constructor
  · intro σ;unfold shuffle;positivity
  · simp [shuffle, Fintype.card_ne_zero]

theorem attained (g : Y → L) (S : Finset Y) : loss shuffle (orbit g) S = risk g S := by
  unfold loss shuffle risk riskCount
  rw [← mul_sum,div_eq_inv_mul]
  simp only [Nat.cast_sum,penalty_eq]

variable [Fintype L]

theorem lower_average (hg : Balanced g) (hm : Distribution μ) (h : Ω → Y → L)
    (S : Finset Y) :
    (riskCount g S : ℝ) ≤ ∑ σ : Perm Y, loss μ h (S.map σ.toEmbedding) := by
  have he (f : Y → L) : (riskCount f S : ℝ) =
      ∑ σ : Perm Y, (penalty f (S.map σ.toEmbedding) : ℝ) := by
    simp only [riskCount,Nat.cast_sum,penalty_map,orbit]
  unfold loss
  rw [sum_comm]
  calc
    _ = ∑ w, μ w * (riskCount g S : ℝ) := by rw [← sum_mul,hm.total,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun w _ => ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hm.pos w)
      have hl : (riskCount g S : ℝ) ≤ riskCount (h w) S := by exact_mod_cast risk_min hg (h w) S
      rw [he (h w)] at hl
      simp only [penalty_eq] at hl
      exact hl

theorem adversary (hg : Balanced g) (hm : Distribution μ) (h : Ω → Y → L)
    (S : Finset Y) :
    ∃ σ : Perm Y, risk g S ≤ loss μ h (S.map σ.toEmbedding) := by
  by_contra! hbad
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun σ _ => hbad σ)
  have he := (lower_average hg hm h S).trans_lt hh
  rw [sum_const,card_univ,nsmul_eq_mul,risk,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at he
  exact lt_irrefl _ he

theorem minimax (hg : Balanced g) (C : Finset (Finset Y)) (hn : C.Nonempty)
    (hc : ∀ S ∈ C, ∀ σ : Perm Y, S.map σ.toEmbedding ∈ C) :
    ∃ S ∈ C, (∀ T ∈ C, loss shuffle (orbit g) T ≤ risk g S) ∧
      ∀ (ν : Ω → ℝ), Distribution ν → ∀ f : Ω → Y → L,
        ∃ T ∈ C, risk g S ≤ loss ν f T := by
  obtain ⟨S,hS,hmax⟩ := exists_max_image C (risk g) hn
  refine ⟨S,hS,fun T ht => (attained g T).trans_le (hmax T ht),?_⟩
  intro ν hm f
  obtain ⟨σ,hσ⟩ := adversary hg hm f S
  exact ⟨_,hc S hS σ,hσ⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
