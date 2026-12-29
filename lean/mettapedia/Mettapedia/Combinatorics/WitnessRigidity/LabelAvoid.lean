import Mettapedia.Combinatorics.WitnessRigidity.LabelMinimax

/-!
# Sampling without replacement by counting all one-point extensions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y : Type*} [Fintype Y] {S T A B : Finset Y} {x : Y}

def avoids (A S : Finset Y) (σ : Perm Y) := ∀ y ∈ S, σ y ∉ A

def avoiding (A S : Finset Y) := ∑ σ : Perm Y, tick (avoids A S σ)

theorem avoiding_eq (h : S.card = T.card) (A : Finset Y) :
    avoiding A S = avoiding A T := by
  obtain ⟨π,rfl⟩ := Perm.exists_map_finset_eq S T h
  symm
  refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ => ?_
  have he : avoids A (S.map π.toEmbedding) σ ↔ avoids A S (σ*π) := by
    constructor
    · exact fun h y hy => h _ (mem_map.mpr ⟨y,hy,rfl⟩)
    · intro h y hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      exact h z hz
  rw [he]
  rfl

theorem extensions (A S : Finset Y) (σ : Perm Y) :
    (∑ y ∈ univ \ S, tick (avoids A (insert y S) σ)) =
      tick (avoids A S σ) * (Fintype.card Y - A.card - S.card) := by
  let U := univ.filter (fun y => σ y ∉ A)
  have he : U.card = Fintype.card Y - A.card := by
    have hh : (∑ y, tick (σ y ∉ A)) = ∑ y, tick (y ∉ A) :=
      Fintype.sum_equiv σ _ _ fun _ => rfl
    rw [tick_sum,tick_sum] at hh
    refine hh.trans ?_
    have hu : univ.filter (fun y => y ∉ A) = univ \ A := by ext; simp
    rw [hu,card_sdiff_of_subset (subset_univ A),card_univ]
  by_cases h : avoids A S σ
  · have hs : S ⊆ U := fun z hz => mem_filter.mpr ⟨mem_univ _,h z hz⟩
    have hf : (univ \ S).filter (fun y => avoids A (insert y S) σ) = U \ S := by
      ext z
      simp [U,avoids,and_comm]
      exact fun _ _ => h
    rw [tick_sum,hf,card_sdiff_of_subset hs,he,tick_true h,one_mul]
  have hi (y : Y) : ¬ avoids A (insert y S) σ :=
    fun hu => h (fun z hz => hu z (mem_insert_of_mem hz))
  simp [tick_false h,tick_false (hi _)]

theorem avoid_step (A : Finset Y) (hx : x ∉ S) :
    avoiding A (insert x S) * (Fintype.card Y - S.card) =
      avoiding A S * (Fintype.card Y - A.card - S.card) := by
  have he := sum_congr (s₁ := univ) rfl (fun σ _ => extensions A S σ)
  rw [sum_comm,← sum_mul] at he
  have hh (y : Y) (hy : y ∈ univ \ S) : avoiding A (insert y S) = avoiding A (insert x S) :=
    avoiding_eq (by rw [card_insert_of_notMem hx,card_insert_of_notMem (mem_sdiff.mp hy).2]) _
  have ht := sum_congr rfl hh
  rw [sum_const,card_sdiff_of_subset (subset_univ S),card_univ,smul_eq_mul,mul_comm] at ht
  exact ht.symm.trans he

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
