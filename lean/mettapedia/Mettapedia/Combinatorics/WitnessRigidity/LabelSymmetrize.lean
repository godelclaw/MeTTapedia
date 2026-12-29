import Mettapedia.Combinatorics.WitnessRigidity.LabelQuota

/-!
# Symmetrizing the deletion loss
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y L : Type*} [Fintype Y] {g : Y → L} {S T : Finset Y}

def penalty (f : Y → L) (S : Finset Y) := ∑ d ∈ S, tick (¬ Onto f (S.erase d))

def orbit (f : Y → L) (σ : Perm Y) := f ∘ σ

def riskCount (f : Y → L) (S : Finset Y) := ∑ σ, penalty (orbit f σ) S

omit [Fintype Y] in
theorem penalty_eq {Ω : Type*} (h : Ω → Y → L) (S : Finset Y) (w : Ω) :
    penalty (h w) S = failures h S w := by simp [penalty,Onto,failures,no_hits]

omit [Fintype Y] in
theorem onto_map (f : Y → L) (σ : Perm Y) (S : Finset Y) :
    Onto f (S.map σ.toEmbedding) ↔ Onto (f ∘ σ) S := by
  constructor
  · intro h a
    obtain ⟨y,hy,he⟩ := h a
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    exact ⟨z,hz,he⟩
  · intro h a
    obtain ⟨z,hz,he⟩ := h a
    exact ⟨_,mem_map.mpr ⟨z,hz,rfl⟩,he⟩

omit [Fintype Y] in
theorem penalty_map (f : Y → L) (σ : Perm Y) (S : Finset Y) :
    penalty f (S.map σ.toEmbedding) = penalty (f ∘ σ) S := by
  unfold penalty
  rw [sum_map]
  simp only [← map_erase, onto_map]

theorem counts_eq (h : S.card = T.card) (f : Y → L) :
    counts f S = counts f T := by
  obtain ⟨π,rfl⟩ := Perm.exists_map_finset_eq S T h
  symm
  refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ => ?_
  rw [onto_map]
  rfl

theorem missed_count (f : Y → L) (S : Finset Y) :
    (∑ σ : Perm Y, tick (¬ Onto (orbit f σ) S)) =
      Fintype.card (Perm Y) - counts f S := by
  have he (σ : Perm Y) : tick (¬ Onto (orbit f σ) S) + tick (Onto (f ∘ σ) S) = 1 := by
    by_cases h : Onto (f ∘ σ) S <;> simp [orbit,h]
  have hi := sum_congr (s₁ := univ) rfl (fun σ _ => he σ)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at hi
  unfold counts
  omega

theorem risk_sum (f : Y → L) (S : Finset Y) :
    riskCount f S = ∑ d ∈ S, (Fintype.card (Perm Y) - counts f (S.erase d)) := by
  unfold riskCount penalty
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => missed_count _ _

theorem risk_size (h : S.card = T.card + 1) (f : Y → L) :
    riskCount f S = S.card * (Fintype.card (Perm Y) - counts f T) := by
  rw [risk_sum]
  have he (d : Y) (hd : d ∈ S) : counts f (S.erase d) = counts f T :=
    counts_eq (by rw [card_erase_of_mem hd,h,Nat.add_sub_cancel]) _
  exact (sum_congr rfl (fun d hd => congrArg (Fintype.card (Perm Y) - ·) (he d hd))).trans
    (by simp)

theorem risk_min [Fintype L] (hg : Balanced g) (f : Y → L) (S : Finset Y) :
    riskCount g S ≤ riskCount f S := by
  rw [risk_sum,risk_sum]
  exact sum_le_sum fun d _ => Nat.sub_le_sub_left (maximal hg f (S.erase d)) _

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
